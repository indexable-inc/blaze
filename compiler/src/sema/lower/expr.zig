const root = @import("../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const lexer = root.lexer;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const macro = root.macro;
const SymId = root.SymId;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const BlockId = root.BlockId;
const FnId = root.FnId;
const NONE = root.NONE;
const CaptureField = root.CaptureField;
const max_params = root.max_params;
const LoweredModule = root.LoweredModule;
const ValKind = root.ValKind;
const Val = root.Val;
const isPairKind = root.isPairKind;
const isPairType = root.isPairType;
const pairKind = root.pairKind;
const pairLocal = root.pairLocal;
const LocalBinding = root.LocalBinding;
const lookupIndexImpl = root.lookupIndexImpl;
const ensureMonoFn = root.ensureMonoFn;
const isRawPointer = root.isRawPointer;
const ensureMonoFnWithConsts = root.ensureMonoFnWithConsts;
const ensureValidateUtf8Fn = root.ensureValidateUtf8Fn;
const isPtrType = root.isPtrType;
const FnLowerer = root.FnLowerer;
const ConstFrame = FnLowerer.ConstFrame;
const receiverItem = FnLowerer.receiverItem;
const typeHasUnknown = FnLowerer.typeHasUnknown;
const InferredBinding = FnLowerer.InferredBinding;
const orderingCode = FnLowerer.orderingCode;
const FpCategory = FnLowerer.FpCategory;
const AtomicOrdering = FnLowerer.AtomicOrdering;
const interrupted_code = FnLowerer.interrupted_code;
const write_zero_code = FnLowerer.write_zero_code;
const other_code = FnLowerer.other_code;
const invalid_data_code = FnLowerer.invalid_data_code;
const io_tag_mask = FnLowerer.io_tag_mask;
const io_custom_tag = FnLowerer.io_custom_tag;
const io_kind_tag = FnLowerer.io_kind_tag;
const inferCallType = FnLowerer.inferCallType;
const PathSegs = FnLowerer.PathSegs;
const collectIdentRefsInSubtree = root.collectIdentRefsInSubtree;
const pushNodeChildren = root.pushNodeChildren;
const intLiteralSuffix = root.intLiteralSuffix;
const inferIntLitType = root.inferIntLitType;
const primitiveFromName = root.primitiveFromName;
const parseByteOrCharLit = root.parseByteOrCharLit;
const resolveLowerType = root.resolveLowerType;
const resolveLowerTypeInAst = root.resolveLowerTypeInAst;

/// Scans subsequent statements in a block for `var_name = Some(expr)` to infer `Option<T>`
/// when a local binding was declared as `let mut var_name = None;` without a type annotation.
pub fn inferNoneOptionHint(self: *FnLowerer, var_sym: SymId, stmts: []const NodeIndex) Allocator.Error!?TypeId {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhss = a.nodes.items(.lhs);
    const rhss = a.nodes.items(.rhs);
    const target_name = self.ws.interner.get(var_sym);
    var stack: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer stack.deinit(self.gpa);
    for (stmts) |s| try stack.append(self.gpa, s);
    while (stack.items.len > 0) {
        const n = stack.pop().?;
        if (n == parser.null_node or n >= tags.len) continue;
        if (tags[n] == .expr_assign and tags[lhss[n]] == .expr_path) {
            const l_s = lhss[lhss[n]];
            const l_e = rhss[lhss[n]];
            if (l_e > l_s and std.mem.eql(u8, self.tokSlice(l_e - 1), target_name)) {
                const rhs_n = rhss[n];
                if (rhs_n != parser.null_node and tags[rhs_n] == .expr_call and tags[lhss[rhs_n]] == .expr_path) {
                    const c_s = lhss[lhss[rhs_n]];
                    const c_e = rhss[lhss[rhs_n]];
                    if (c_e > c_s and std.mem.eql(u8, self.tokSlice(c_e - 1), "Some")) {
                        const cargs = a.callArgs(rhs_n);
                        if (cargs.len == 1) {
                            const inner = cargs[0];
                            if (tags[inner] == .expr_tuple) {
                                const elems = a.extra_data.items[lhss[inner]..rhss[inner]];
                                var etys: [8]TypeId = @splat(typeck.TY_ERROR);
                                const n_e = @min(elems.len, 8);
                                // A loop can consume the previous iteration before this assignment.
                                // Preserve the word layout for unresolved loop-carried inputs.
                                for (elems[0..n_e], 0..) |elem, i| {
                                    etys[i] = try self.hintReceiverType(elem, stmts, n) orelse if (tags[elem] == .expr_path) typeck.TY_U64 else typeck.TY_ERROR;
                                }
                                const tup_ty = try self.tctx.internTuple(self.gpa, etys[0..n_e]);
                                return try self.tctx.internOption(self.gpa, tup_ty);
                            }
                            if (tags[inner] == .expr_struct_lit) {
                                const sn = self.tokSlice(a.nodes.items(.main_tok)[inner]);
                                if (self.ws.interner.lookup(sn)) |ssym| {
                                    if (self.lookupBlockUse(ssym) orelse self.res.lookupType(ssym)) |ti| {
                                        if (self.tctx.item_to_type.get(ti)) |sty| {
                                            return try self.tctx.internOption(self.gpa, sty);
                                        }
                                    }
                                }
                            }
                            if (try self.hintReceiverType(inner, stmts, n)) |ity| {
                                return try self.tctx.internOption(self.gpa, ity);
                            }
                        }
                    }
                } else if (rhs_n != parser.null_node) {
                    if (try self.hintReceiverType(rhs_n, stmts, n)) |rty| {
                        if (rty < self.tctx.types.len and self.tctx.types.items(.tag)[rty] == .option_ty) return rty;
                    }
                }
            }
        }
        if (tags[n] == .expr_assign and rhss[n] != parser.null_node and tags[rhss[n]] == .expr_method_call) {
            const call = rhss[n];
            const mname = self.tokSlice(a.nodes.items(.main_tok)[call]);
            if (try self.localPathSym(lhss[call]) == var_sym and
                (std.mem.eql(u8, mname, "unwrap") or std.mem.eql(u8, mname, "expect") or
                    std.mem.eql(u8, mname, "unwrap_or") or std.mem.eql(u8, mname, "unwrap_or_else")))
            {
                if (try self.hintReceiverType(lhss[n], stmts, n)) |lty| {
                    return try self.tctx.internOption(self.gpa, lty);
                }
            }
        }
        if (tags[n] == .expr_method_call and try self.localPathSym(lhss[n]) == var_sym) {
            const mname = self.tokSlice(a.nodes.items(.main_tok)[n]);
            const margs = a.methodCallArgs(n);
            if (std.mem.eql(u8, mname, "unwrap_or") and margs.len == 1) {
                const arg = margs[0];
                if (tags[arg] == .expr_path) {
                    const segs = self.collectPathSegments(lhss[arg], rhss[arg]);
                    if (segs.len >= 2) {
                        if (try self.scopedOwner(segs)) |oi| {
                            if (self.tctx.item_to_type.get(oi)) |oty| return try self.tctx.internOption(self.gpa, oty);
                        }
                    }
                }
                if (try self.hintReceiverType(arg, stmts, n)) |aty| {
                    return try self.tctx.internOption(self.gpa, aty);
                }
            }
        }
        try pushNodeChildren(self.gpa, a, n, lhss[n], rhss[n], &stack);
    }
    return null;
}

pub fn localPathSym(self: *FnLowerer, node: NodeIndex) Allocator.Error!SymId {
    const a = self.ast();
    if (node == parser.null_node or a.nodes.items(.tag)[node] != .expr_path) return .empty;
    const start = a.nodes.items(.lhs)[node];
    if (a.nodes.items(.rhs)[node] != start + 1) return .empty;
    return self.ws.interner.intern(self.gpa, self.tokSlice(start));
}

pub fn isEmptyArrayInit(self: *FnLowerer, node: NodeIndex) bool {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    var expr = node;
    while (tags[expr] == .expr_paren) expr = lhs[expr];
    if (tags[expr] == .expr_unary and self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[expr]] == .amp) {
        expr = lhs[expr];
        while (tags[expr] == .expr_paren) expr = lhs[expr];
    }
    return tags[expr] == .expr_array and lhs[expr] == a.nodes.items(.rhs)[expr];
}

pub fn needsLocalHint(self: *FnLowerer, node: NodeIndex) Allocator.Error!bool {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const name = switch (tags[node]) {
        .expr_unary => return self.isEmptyArrayInit(node),
        .expr_tuple => {
            for (a.extra_data.items[a.nodes.items(.lhs)[node]..a.nodes.items(.rhs)[node]]) |field| {
                if (tags[field] == .expr_array_repeat or tags[field] == .expr_array) return true;
            }
            return false;
        },
        .expr_array_repeat, .expr_array, .expr_macro_call => return true,
        .expr_literal => return self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[node]] == .int_lit,
        .expr_try => return true,
        .expr_call => blk: {
            const callee = a.nodes.items(.lhs)[node];
            if (tags[callee] != .expr_path) return true; // A later field store can constrain a closure call result.
            const path = self.collectPathSegments(a.nodes.items(.lhs)[callee], a.nodes.items(.rhs)[callee]);
            if (path.len == 0) return false;
            if (path.len == 1) {
                if (try self.resolveFreeFnItem(path)) |item| {
                    if (self.tctx.fn_sigs.get(item)) |sig| {
                        if (sig.ret_ty < self.tctx.types.len and self.tctx.types.items(.tag)[sig.ret_ty] == .array) return true;
                    }
                }
            }
            // An associated function can depend on omitted impl parameters
            // even when none of its arguments mention them.
            if (path.len >= 2 and path.toks[path.len - 2] + 2 == path.toks[path.len - 1]) {
                if (try self.scopedOwner(path)) |item| {
                    const kind = self.res.items.items(.kind)[item];
                    if (kind == .struct_def or kind == .enum_def) {
                        const fi = self.res.items.items(.file_id)[item];
                        const decl = self.res.items.items(.ast_node)[item];
                        if ((try typeck.extractItemGenericParams(self.gpa, self.ws, fi, decl)).len != 0) return true;
                    }
                }
            }
            break :blk self.tokSlice(path.toks[path.len - 1]);
        },
        .expr_paren => return self.needsLocalHint(a.nodes.items(.lhs)[node]),
        .expr_method_call => blk: {
            const method = self.tokSlice(a.nodes.items(.main_tok)[node]);
            if (std.mem.eql(u8, method, "into_iter") or std.mem.eql(u8, method, "context") or std.mem.eql(u8, method, "with_context") or
                std.mem.eql(u8, method, "map_err") or std.mem.eql(u8, method, "ok") or std.mem.eql(u8, method, "ok_or") or std.mem.eql(u8, method, "ok_or_else"))
                return self.needsLocalHint(a.nodes.items(.lhs)[node]);
            break :blk method;
        },
        else => return false,
    };
    for ([_][]const u8{ "from_fn", "collect", "try_into", "default", "new", "with_capacity", "unwrap", "expect", "parse" }) |candidate| {
        if (std.mem.eql(u8, name, candidate)) return true;
    }
    return false;
}

// An omitted alias argument names a declaration parameter, not a
// runtime layout. Keep fixed arguments and defer holes to insert/push.
pub fn collectionArg(self: *FnLowerer, declared: TypeId, hint: TypeId) TypeId {
    const tags = self.tctx.types.items(.tag);
    if (declared != typeck.TY_ERROR and tags[declared] != .generic_param) return declared;
    return if (tags[hint] == .generic_param) typeck.TY_ERROR else hint;
}

pub fn inferLocalInitHint(self: *FnLowerer, var_sym: SymId, init_node: NodeIndex, stmts: []const NodeIndex) Allocator.Error!?TypeId {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhss = a.nodes.items(.lhs);
    const rhss = a.nodes.items(.rhs);
    if (tags[init_node] == .expr_tuple) {
        const fields = a.extra_data.items[lhss[init_node]..rhss[init_node]];
        const hints = try self.gpa.alloc(TypeId, fields.len);
        defer self.gpa.free(hints);
        @memset(hints, typeck.TY_ERROR);
        _ = try inferUses(self, var_sym, .array, stmts, &.{}, hints);
        for (hints) |hint| if (hint != typeck.TY_ERROR) return try self.tctx.internTuple(self.gpa, hints);
        return null;
    }
    if (self.isEmptyArrayInit(init_node)) return self.inferLocalUses(var_sym, .empty_array, stmts, &.{});
    if (tags[init_node] == .expr_array or tags[init_node] == .expr_array_repeat) {
        // The repeat count never constrains the element type.
        const values: []const NodeIndex = if (tags[init_node] == .expr_array)
            a.extra_data.items[lhss[init_node]..rhss[init_node]]
        else
            lhss[init_node..][0..1];
        for (values) |value| {
            if (tags[value] != .expr_literal) continue;
            const tok = a.nodes.items(.main_tok)[value];
            const raw = self.tokSlice(tok);
            const unsuffixed = switch (self.lexed().tokens.items(.tag)[tok]) {
                .int_lit => intLiteralSuffix(raw) == null,
                .float_lit => !std.mem.endsWith(u8, raw, "f32") and !std.mem.endsWith(u8, raw, "f64"),
                else => false,
            };
            if (unsuffixed) return self.inferLocalUses(var_sym, .array, stmts, &.{});
        }
    }
    // Infer an omitted owner parameter from a later push(&mut self, value: T).
    if (tags[init_node] == .expr_method_call and std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[init_node]), "unwrap")) infer: {
        const call = lhss[init_node];
        if (tags[call] != .expr_call or tags[lhss[call]] != .expr_path) break :infer;
        const path = self.collectPathSegments(lhss[lhss[call]], rhss[lhss[call]]);
        if (path.len < 2 or path.toks[path.len - 1] != path.toks[path.len - 2] + 2 or
            !std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "new")) break :infer;
        const item = try self.scopedOwner(path) orelse break :infer;
        const items = &self.res.items;
        if (items.items(.kind)[item] != .struct_def) break :infer;
        const params = try typeck.extractItemGenericParams(self.gpa, self.ws, items.items(.file_id)[item], items.items(.ast_node)[item]);
        if (params.len != 1 or params.is_const[0]) break :infer;
        const declared = self.tctx.item_to_type.get(item) orelse break :infer;
        const method = self.lookupReceiverMethod(declared, items.items(.name)[item], try self.ws.interner.intern(self.gpa, "push")) orelse break :infer;
        const sig = self.tctx.fn_sigs.get(method) orelse break :infer;
        const inputs = self.tctx.fnSigParams(sig);
        if (inputs.len != 2 or !inputs[0].is_self) break :infer;
        const value = inputs[1].ty;
        if (self.tctx.types.items(.tag)[value] != .generic_param or self.tctx.types.items(.a)[value] != params.syms[0].index()) break :infer;
        const arg = try self.inferLocalUses(var_sym, .push_arg, stmts, &.{}) orelse break :infer;
        var key = typeck.GenericTypeKey{ .item_id = item };
        key.type_args[0] = arg;
        return try self.inferredStructType(declared, params, key);
    }
    const vec_ctor = tags[init_node] == .expr_macro_call or tags[init_node] == .expr_call and tags[lhss[init_node]] == .expr_path and blk: {
        const callee = lhss[init_node];
        const path = self.collectPathSegments(lhss[callee], rhss[callee]);
        if (path.len >= 2 and typeck.isOnceType(self.tokSlice(path.toks[path.len - 2])))
            return self.inferLocalUses(var_sym, .once, stmts, &.{});
        if (path.len < 2) break :blk false;
        const owner = self.tokSlice(path.toks[path.len - 2]);
        if (std.mem.eql(u8, owner, "HashSet") or std.mem.eql(u8, owner, "BTreeSet"))
            return self.inferLocalUses(var_sym, .set, stmts, &.{});
        if (std.mem.eql(u8, owner, "HashMap") or std.mem.eql(u8, owner, "BTreeMap"))
            return self.inferLocalUses(var_sym, .map, stmts, &.{});
        if (!std.mem.eql(u8, owner, "Vec")) {
            const item = try self.scopedOwner(path) orelse break :blk false;
            if (self.res.items.items(.kind)[item] != .type_alias) break :blk false;
            const ty = self.tctx.item_to_type.get(item) orelse break :blk false;
            switch (self.tctx.types.items(.tag)[ty]) {
                .map_ty => return self.inferLocalUses(var_sym, .map, stmts, &.{}),
                .set_ty => return self.inferLocalUses(var_sym, .set, stmts, &.{}),
                .vec_ty => break :blk true,
                else => break :blk false,
            }
        }
        const method = self.tokSlice(path.toks[path.len - 1]);
        break :blk std.mem.eql(u8, method, "new") or std.mem.eql(u8, method, "with_capacity");
    };
    const kind: LocalHintKind = if (vec_ctor) .vector else if (tags[init_node] == .expr_literal) .integer else .other;
    const inferred = try self.inferLocalUses(var_sym, kind, stmts, &.{}) orelse return null;
    // A borrowed view cannot determine an owned call/try initializer layout (e.g. Vec/String),
    // though an array literal `[a, b]` can still inherit its element type from a slice view.
    const is_array_init = tags[init_node] == .expr_array or tags[init_node] == .expr_array_repeat;
    if (kind == .other and !is_array_init and (inferred == typeck.TY_STR or inferred == typeck.TY_SLICE_U8 or self.tctx.types.items(.tag)[inferred] == .slice)) return null;
    return inferred;
}

pub const LocalHintKind = enum { vector, set, map, integer, array, empty_array, once, push_arg, other };

pub fn arrayArgumentHint(self: *FnLowerer, kind: LocalHintKind, item: ?ItemId, name: []const u8, index: usize, first: usize) ?TypeId {
    if (item) |id| {
        if (self.tctx.fn_sigs.get(id)) |sig| {
            const params = self.tctx.fnSigParams(sig);
            if (index >= params.len) return null;
            const ty = params[index].ty;
            const elem = self.arrayElemHint(ty);
            if (kind == .empty_array) return if (elem != typeck.TY_ERROR) ty else null;
            return if (self.tctx.isInt(elem) or self.tctx.isFloat(elem)) ty else null;
        }
    }
    if (index == first) {
        for ([_][]const u8{ "encode_utf8", "read", "read_exact", "write", "write_all", "from_utf8", "from_utf8_lossy" }) |builtin_name| {
            if (std.mem.eql(u8, name, builtin_name)) return typeck.TY_SLICE_U8;
        }
    }
    return null;
}

pub fn argumentLocal(self: *FnLowerer, kind: LocalHintKind, node: NodeIndex) Allocator.Error!SymId {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    if (kind == .array and tags[node] == .expr_index and tags[a.nodes.items(.rhs)[node]] == .expr_range)
        return self.localPathSym(a.nodes.items(.lhs)[node]);
    return self.localPathSym(node);
}

pub fn hintCallItem(self: *FnLowerer, segs: PathSegs) Allocator.Error!?ItemId {
    if (segs.len == 0) return null;
    if (try self.associatedPathMethod(segs)) |method| return method.item;
    return self.resolveFreeFnItem(segs);
}

// Look through earlier let bindings before the loop body has been lowered.
pub fn hintReceiverType(self: *FnLowerer, node: NodeIndex, stmts: []const NodeIndex, use_node: NodeIndex) Allocator.Error!?TypeId {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const main = a.nodes.items(.main_tok);
    const item = switch (tags[node]) {
        .expr_literal => return switch (self.lexed().tokens.items(.tag)[main[node]]) {
            .byte_lit => typeck.TY_U8,
            .str_lit, .raw_str_lit => try self.tctx.internRef(self.gpa, typeck.TY_STR, false),
            .int_lit => intLiteralSuffix(self.tokSlice(main[node])),
            else => null,
        },
        .expr_cast => {
            const target = a.nodes.items(.rhs)[node];
            if (wildcardPointerMutability(a, self.lexed(), target)) |is_mut| {
                const source = try self.hintReceiverType(lhs[node], stmts, use_node) orelse return null;
                return try self.inferPointerCast(source, is_mut);
            }
            return try resolveLowerTypeInAst(a, self.gpa, self.ws, self.res, self.tctx, self.file_id, target, &self.localSubst());
        },
        .expr_paren => return self.hintReceiverType(lhs[node], stmts, use_node),
        .expr_struct_lit => {
            const path = self.structLiteralPath(main[node]);
            if (path.len == 0) return null;
            if (std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "Self")) return self.self_ty;
            const owner = try self.structLiteralItem(path) orelse return null;
            return self.tctx.item_to_type.get(owner);
        },
        .expr_field => {
            const base = try self.hintReceiverType(lhs[node], stmts, use_node) orelse return null;
            if (self.lexed().tokens.items(.tag)[main[node]] == .int_lit) {
                const index = std.fmt.parseInt(u32, self.tokSlice(main[node]), 10) catch return null;
                const owner = self.tctx.derefAll(base);
                const field = self.tupleField(owner, index) orelse self.tctx.lookupStructFieldByIndex(owner, index) orelse return null;
                return field.ty;
            }
            const key = try self.ws.interner.intern(self.gpa, self.tokSlice(main[node]));
            const field = self.tctx.lookupStructField(self.tctx.derefAll(base), key) orelse return null;
            return field.ty;
        },
        .expr_path => {
            const sym = try self.localPathSym(node);
            if (sym == .empty) return null;
            var i = stmts.len;
            while (i != 0) {
                i -= 1;
                const stmt = stmts[i];
                if (tags[stmt] != .stmt_let or main[stmt] >= main[use_node]) continue;
                const info = a.letInfo(stmt);
                const binding = try typeck.extractPatNameInAst(self.ast(), self.gpa, self.ws, self.file_id, info.pat);
                if (binding != sym) continue;
                if (info.ty != parser.null_node)
                    return try resolveLowerTypeInAst(a, self.gpa, self.ws, self.res, self.tctx, self.file_id, info.ty, &self.localSubst());
                if (info.init_expr == parser.null_node) return null;
                return self.hintReceiverType(info.init_expr, stmts[0..i], stmt);
            }
            const local = self.lookupLocal(sym) orelse return null;
            return local.ty;
        },
        .expr_call => blk: {
            const callee = lhs[node];
            if (tags[callee] != .expr_path) return null;
            const path = self.collectPathSegments(lhs[callee], a.nodes.items(.rhs)[callee]);
            if (path.len > 0 and std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "Wrapping") and a.callArgs(node).len == 1) {
                const inner = try self.hintReceiverType(a.callArgs(node)[0], stmts, use_node) orelse return null;
                return try self.tctx.internWrapping(self.gpa, self.ws, inner);
            }
            if (path.len >= 2 and std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "String") and
                std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "from"))
                return try self.tctx.internString(self.gpa);
            break :blk try self.hintCallItem(path) orelse return null;
        },
        .expr_macro_call => {
            // Match vec! lowering's first-element inference without emitting IR.
            const end = a.nodes.items(.rhs)[node];
            const tokens = self.lexed().tokens.items(.tag);
            var bang = main[node];
            while (bang < end and tokens[bang] != .bang) bang += 1;
            if (bang == main[node] or bang + 3 >= end or !std.mem.eql(u8, self.tokSlice(bang - 1), "vec")) return null;
            const first = bang + 2;
            if (tokens[first] != .int_lit or (first + 2 != end and tokens[first + 1] != .comma)) return null;
            return try self.tctx.internVec(self.gpa, inferIntLitType(self.tokSlice(first), typeck.TY_ERROR));
        },
        .expr_method_call => blk: {
            const ty = try self.hintReceiverType(lhs[node], stmts, node) orelse return null;
            const name = self.tokSlice(main[node]);
            if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .vec_ty and
                a.methodCallArgs(node).len == 0 and std.mem.eql(u8, name, "into_iter"))
                return try self.tctx.internVecIter(self.gpa, self.tctx.types.items(.a)[ty]);
            if (ty < self.tctx.types.len and (std.mem.eql(u8, name, "unwrap") or std.mem.eql(u8, name, "unwrap_unchecked"))) {
                const tag = self.tctx.types.items(.tag)[ty];
                if (tag == .result_ty or tag == .option_ty) return self.tctx.types.items(.a)[ty];
            }
            const owner = self.tctx.structNameSym(ty) orelse return null;
            const method = try self.ws.interner.intern(self.gpa, name);
            break :blk self.lookupReceiverMethod(self.tctx.derefAll(ty), owner, method) orelse return null;
        },
        else => return null,
    };
    const sig = self.tctx.fn_sigs.get(item) orelse return null;
    return sig.ret_ty;
}

pub fn inferLocalUses(self: *FnLowerer, var_sym: SymId, kind: LocalHintKind, stmts: []const NodeIndex, closure_params: []const InferredBinding) Allocator.Error!?TypeId {
    return inferUses(self, var_sym, kind, stmts, closure_params, null);
}

fn inferUses(self: *FnLowerer, var_sym: SymId, kind: LocalHintKind, stmts: []const NodeIndex, closure_params: []const InferredBinding, projections: ?[]TypeId) Allocator.Error!?TypeId {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhss = a.nodes.items(.lhs);
    const rhss = a.nodes.items(.rhs);
    const target_name = self.ws.interner.get(var_sym);
    var elem_ty: ?TypeId = null;
    var view_fallback: ?TypeId = null;

    var stack: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer stack.deinit(self.gpa);
    for (stmts) |stmt| {
        if (tags[stmt] == .stmt_let) {
            const pat = a.letInfo(stmt).pat;
            const binding = try typeck.extractPatNameInAst(self.ast(), self.gpa, self.ws, self.file_id, pat);
            if (binding == var_sym) {
                try pushNodeChildren(self.gpa, a, stmt, lhss[stmt], rhss[stmt], &stack);
                break;
            }
        }
        try stack.append(self.gpa, stmt);
    }
    while (stack.items.len > 0 and elem_ty == null) {
        const n = stack.pop().?;
        if (n == parser.null_node or n >= tags.len) continue;
        if (projections) |hints| {
            try pushNodeChildren(self.gpa, a, n, lhss[n], rhss[n], &stack);
            if (tags[n] != .expr_call or tags[lhss[n]] != .expr_path) continue;
            const path = self.collectPathSegments(lhss[lhss[n]], rhss[lhss[n]]);
            for (a.callArgs(n), 0..) |arg, i| {
                const field = if (tags[arg] == .expr_unary and self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[arg]] == .amp) lhss[arg] else arg;
                if (tags[field] != .expr_field or try self.localPathSym(lhss[field]) != var_sym) continue;
                const index = std.fmt.parseInt(usize, self.tokSlice(a.nodes.items(.main_tok)[field]), 10) catch continue;
                if (index >= hints.len) continue;
                const ty = self.arrayArgumentHint(.array, try self.hintCallItem(path), "", i, 0) orelse continue;
                hints[index] = self.tctx.derefAll(ty);
            }
            continue;
        }
        if (kind == .push_arg) {
            if (tags[n] == .expr_method_call and try self.localPathSym(lhss[n]) == var_sym and
                std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[n]), "push") and a.methodCallArgs(n).len == 1)
            {
                const arg = a.methodCallArgs(n)[0];
                if (tags[arg] == .expr_method_call and a.methodCallArgs(arg).len == 0 and
                    std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[arg]), "to_string"))
                    return try self.tctx.internString(self.gpa);
                if (try self.hintReceiverType(arg, stmts, n)) |ty| {
                    if (ty != typeck.TY_ERROR and self.tctx.types.items(.tag)[ty] != .generic_param and
                        self.tctx.types.items(.tag)[ty] != .type_var) return ty;
                }
            }
            try pushNodeChildren(self.gpa, a, n, lhss[n], rhss[n], &stack);
            continue;
        }
        // Unsuffixed counters used as indices carry usize into later tuple pushes.
        if (kind == .integer and tags[n] != .expr_call and tags[n] != .expr_assign) {
            if (tags[n] == .expr_index and try self.localPathSym(rhss[n]) == var_sym) return typeck.TY_USIZE;
            try pushNodeChildren(self.gpa, a, n, lhss[n], rhss[n], &stack);
            continue;
        }
        switch (tags[n]) {
            .expr_for => {
                // A named array element needs its binding's hint before the loop.
                const parts = a.extra_data.items[lhss[n]..rhss[n]];
                if (tags[parts[0]] == .pat_tuple and tags[parts[1]] == .expr_array) {
                    const pats = a.extra_data.items[lhss[parts[0]]..rhss[parts[0]]];
                    for (a.extra_data.items[lhss[parts[1]]..rhss[parts[1]]]) |row| {
                        if (tags[row] != .expr_tuple) continue;
                        const fields = a.extra_data.items[lhss[row]..rhss[row]];
                        if (fields.len != pats.len) continue;
                        for (fields, pats) |field, pat| {
                            if (try self.localPathSym(field) != var_sym) continue;
                            const ty = try self.loopBindingHint(pat, parts[2]);
                            if (ty == typeck.TY_STR or (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .slice)) {
                                if (view_fallback == null) view_fallback = ty;
                                continue;
                            }
                            if (ty != typeck.TY_ERROR) return ty;
                        }
                    }
                }
            },
            .expr_closure => if (kind == .vector or kind == .set or kind == .map) {
                // Resolve writes before capture freezes the collection layout
                // and before a capacity reservation needs its element stride.
                const info = a.closureInfo(n);
                var scoped: std.ArrayListUnmanaged(InferredBinding) = .empty;
                defer scoped.deinit(self.gpa);
                try scoped.appendSlice(self.gpa, closure_params);
                for (0..info.param_count) |i| {
                    const annotation = info.param_pairs[2 * i + 1];
                    const ty = if (annotation == parser.null_node) typeck.TY_ERROR else try resolveLowerTypeInAst(self.ast(), self.gpa, self.ws, self.res, self.tctx, self.file_id, annotation, &self.localSubst());
                    try self.inferBindings(self.file_id, self.macro_ast, info.param_pairs[2 * i], ty, &scoped);
                }
                for (scoped.items[closure_params.len..]) |binding| {
                    if (binding.name == var_sym) break;
                } else {
                    const body: []const NodeIndex = if (tags[info.body] == .expr_block) a.extra_data.items[lhss[info.body]..rhss[info.body]] else &[_]NodeIndex{info.body};
                    if (try self.inferLocalUses(var_sym, kind, body, scoped.items)) |ty| return ty;
                }
                continue;
            },
            .stmt_let => if (kind == .vector) {
                const info = a.letInfo(n);
                const call = info.init_expr;
                if (info.ty != parser.null_node and call != parser.null_node and tags[call] == .expr_method_call and
                    try self.localPathSym(lhss[call]) == var_sym and std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[call]), "pop"))
                {
                    const ty = try resolveLowerTypeInAst(self.ast(), self.gpa, self.ws, self.res, self.tctx, self.file_id, info.ty, &self.localSubst());
                    if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .option_ty)
                        return try self.tctx.internVec(self.gpa, self.tctx.types.items(.a)[ty]);
                }
            },
            .expr_return => {
                const value = lhss[n];
                if (value == parser.null_node) continue;
                if (try self.localPathSym(value) == var_sym) return self.abi.ret_ty;
                // Only a returned constructor inherits the function's payload type.
                // Implicit returns are handled by the block's tail bindings.
                if (tags[value] == .expr_call and self.abi.ret_ty < self.tctx.types.len) {
                    const args = a.callArgs(value);
                    const ctor = try self.localPathSym(lhss[value]);
                    if (args.len == 1 and ctor != .empty and try self.localPathSym(args[0]) == var_sym) {
                        const tag = self.tctx.types.items(.tag)[self.abi.ret_ty];
                        const name = self.ws.interner.get(ctor);
                        if ((tag == .result_ty and std.mem.eql(u8, name, "Ok")) or
                            (tag == .option_ty and std.mem.eql(u8, name, "Some")))
                            return self.tctx.types.items(.a)[self.abi.ret_ty];
                    }
                }
            },
            .expr_assign => {
                if (kind == .array and tags[lhss[n]] == .expr_index and try self.localPathSym(lhss[lhss[n]]) == var_sym) {
                    if (try self.hintReceiverType(rhss[n], stmts, n)) |ty| {
                        if (self.tctx.isInt(ty) or self.tctx.isFloat(ty)) elem_ty = ty;
                    }
                } else if (try self.localPathSym(lhss[n]) == var_sym) {
                    if (try self.hintReceiverType(rhss[n], stmts, n)) |source| return source;
                } else if (try self.localPathSym(rhss[n]) == var_sym) {
                    if (try self.hintReceiverType(lhss[n], stmts, n)) |dest| return dest;
                }
            },
            .expr_struct_lit => {
                for (a.extra_data.items[lhss[n]..rhss[n]]) |field| {
                    if (tags[field] != .expr_struct_field) continue;
                    const key = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[field]));
                    const value = if (rhss[field] == parser.null_node) key else try self.localPathSym(rhss[field]);
                    if (value != var_sym) continue;
                    var tok = a.nodes.items(.main_tok)[n];
                    const tt = self.lexed().tokens.items(.tag);
                    while (tok + 2 < tt.len and tt[tok + 2].isIdentLike() and tt[tok + 1] == .colon_colon) tok += 2;
                    const name = self.tokSlice(tok);
                    const ty = if (std.mem.eql(u8, name, "Self")) self.self_ty else blk: {
                        const type_name = try self.ws.interner.intern(self.gpa, name);
                        const item = self.lookupBlockUse(type_name) orelse self.res.scopedType(self.scope, type_name) orelse self.res.lookupType(type_name) orelse continue;
                        break :blk self.tctx.item_to_type.get(item) orelse continue;
                    };
                    if (self.tctx.lookupStructField(ty, key)) |loc| {
                        if (!FnLowerer.typeHasParam(self.tctx, loc.ty)) return loc.ty;
                    }
                }
            },
            .expr_call => call_hint: {
                const cargs = a.callArgs(n);
                if (tags[lhss[n]] == .expr_path) {
                    const segs = self.collectPathSegments(lhss[lhss[n]], rhss[lhss[n]]);
                    if (segs.len > 0) {
                        const fn_nm = self.tokSlice(segs.toks[segs.len - 1]);
                        if (cargs.len == 2 and std.mem.eql(u8, fn_nm, "swap") and
                            (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "mem")))
                        {
                            for (cargs) |arg| {
                                if (tags[arg] != .expr_unary or rhss[arg] != 1 or
                                    self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[arg]] != .amp) break;
                            } else {
                                for (cargs, 0..) |arg, i| {
                                    if (try self.localPathSym(lhss[arg]) != var_sym) continue;
                                    if (try self.hintReceiverType(lhss[cargs[1 - i]], stmts, n)) |ty| return ty;
                                }
                            }
                        }
                        if (kind == .integer) break :call_hint;
                        if ((std.mem.eql(u8, fn_nm, "from_le_bytes") or std.mem.eql(u8, fn_nm, "from_be_bytes") or std.mem.eql(u8, fn_nm, "from_ne_bytes") or
                            (segs.len >= 2 and ((std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "OsString") and std.mem.eql(u8, fn_nm, "from_vec")) or
                                (std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "String") and (std.mem.eql(u8, fn_nm, "from_utf8") or std.mem.eql(u8, fn_nm, "from_utf8_unchecked")))))) and cargs.len == 1)
                        {
                            if (tags[cargs[0]] == .expr_path and rhss[cargs[0]] > lhss[cargs[0]] and std.mem.eql(u8, self.tokSlice(rhss[cargs[0]] - 1), target_name)) {
                                elem_ty = typeck.TY_U8;
                                break;
                            }
                        }
                        for (cargs, 0..) |arg, ai| {
                            const borrowed = tags[arg] == .expr_unary and self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[arg]] == .amp;
                            if (try self.argumentLocal(kind, if (borrowed) lhss[arg] else arg) != var_sym) continue;
                            if (!borrowed and segs.len == 1) {
                                const sty = try self.tupleConstructorType(fn_nm, typeck.TY_ERROR);
                                if (sty < self.tctx.types.len and self.tctx.types.items(.tag)[sty] == .struct_ty) {
                                    const field = self.tctx.lookupStructFieldByIndex(sty, @intCast(ai)) orelse break;
                                    if (!FnLowerer.typeHasParam(self.tctx, field.ty)) return field.ty;
                                    break;
                                }
                            }
                            const resolved_item = try self.hintCallItem(segs);
                            if (kind == .array or kind == .empty_array) {
                                if (self.arrayArgumentHint(kind, resolved_item, fn_nm, ai, 0)) |hint| return hint;
                                continue;
                            }
                            const item = resolved_item orelse break;
                            const sig = self.tctx.fn_sigs.get(item) orelse break;
                            const params = self.tctx.fnSigParams(sig);
                            if (ai >= params.len) break;
                            const ty = params[ai].ty;
                            if (kind == .vector and borrowed) {
                                if (self.tctx.sliceElemType(ty)) |elem| {
                                    const tag = self.tctx.types.items(.tag)[elem];
                                    if (tag == .generic_param or tag == .type_var) continue;
                                }
                            }
                            // A later generic consumer like Owned::new(value)
                            // doesn't constrain value until its parameter is bound.
                            if (ty == typeck.TY_ERROR or ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] == .generic_param or
                                self.tctx.types.items(.tag)[ty] == .type_var) continue;
                            const target = if (borrowed) self.tctx.derefAll(ty) else ty;
                            if (target == typeck.TY_ERROR or target >= self.tctx.types.len) continue;
                            const tag = self.tctx.types.items(.tag)[target];
                            if (tag == .generic_param or tag == .type_var) continue;
                            // A view constrains the element type but loses the array length.
                            if (target == typeck.TY_STR or target == typeck.TY_SLICE_U8 or tag == .slice) {
                                if (kind == .vector) {
                                    if (self.tctx.sliceElemType(target)) |selem| {
                                        elem_ty = selem;
                                        break;
                                    }
                                }
                                if (view_fallback == null) view_fallback = target;
                                continue;
                            }
                            if (FnLowerer.typeHasParam(self.tctx, target)) continue;
                            return target;
                        }
                    }
                }
            },
            .expr_method_call => {
                const mname = self.tokSlice(a.nodes.items(.main_tok)[n]);
                const args = a.methodCallArgs(n);
                var recv = lhss[n];
                if (tags[recv] == .expr_index) recv = lhss[recv];
                const receiver = try self.localPathSym(recv);
                // A window compared to an unsuffixed array constrains its element type.
                if (kind == .array and args.len == 1 and tags[args[0]] == .expr_closure and
                    tags[recv] == .expr_method_call and std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[recv]), "windows"))
                {
                    const info = a.closureInfo(args[0]);
                    const body = info.body;
                    if (info.param_count == 1 and tags[body] == .expr_binary) {
                        const op = self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[body]];
                        const param = try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, info.param_pairs[0]);
                        const left = try self.localPathSym(lhss[body]);
                        const right = try self.localPathSym(rhss[body]);
                        if ((op == .eq_eq or op == .bang_eq) and param != .empty and param != var_sym and
                            ((left == param and right == var_sym) or (right == param and left == var_sym)))
                        {
                            if (self.lookupLocal(try self.localPathSym(lhss[recv]))) |buffer| {
                                const elem = self.arrayElemHint(buffer.ty);
                                if (self.tctx.isInt(elem)) return try self.tctx.internSlice(self.gpa, elem);
                            }
                        }
                    }
                }
                if (kind == .vector and receiver == var_sym and recv == lhss[n] and args.len == 1 and std.mem.eql(u8, mname, "extend")) {
                    if (self.lookupLocal(try self.localPathSym(args[0]))) |local| {
                        if (local.ty < self.tctx.types.len) switch (self.tctx.types.items(.tag)[local.ty]) {
                            .vec_ty, .array, .option_ty, .range_ty => {
                                const elem = self.tctx.types.items(.a)[local.ty];
                                if (elem != typeck.TY_ERROR) return try self.tctx.internVec(self.gpa, elem);
                            },
                            else => {},
                        };
                    }
                }
                // Let the first slice supply the element type during lowering before
                // defaulting any later unsuffixed push argument to i32.
                if (kind == .vector and receiver == var_sym and args.len == 1 and std.mem.eql(u8, mname, "extend_from_slice")) return null;
                const once_set = kind == .once and args.len == 1 and std.mem.eql(u8, mname, "set");
                const push = kind == .vector and args.len == 1 and std.mem.eql(u8, mname, "push");
                const insert = ((kind == .set and args.len == 1) or (kind == .map and args.len == 2)) and std.mem.eql(u8, mname, "insert");
                if (receiver == var_sym and recv == lhss[n] and (once_set or push or insert)) {
                    var types: [2]TypeId = undefined;
                    for (args, 0..) |arg, i| {
                        var source = arg;
                        if (tags[source] == .expr_method_call and a.methodCallArgs(source).len == 0 and
                            std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[source]), "clone"))
                            source = lhss[source];
                        const sym = try self.localPathSym(source);
                        var bindings = closure_params;
                        const ty = blk: {
                            while (bindings.len != 0) {
                                const binding = bindings[bindings.len - 1];
                                if (binding.name == sym) break :blk binding.ty;
                                bindings = bindings[0 .. bindings.len - 1];
                            }
                            if (tags[source] == .expr_literal) {
                                const tok = a.nodes.items(.main_tok)[source];
                                break :blk switch (self.lexed().tokens.items(.tag)[tok]) {
                                    .int_lit => inferIntLitType(self.tokSlice(tok), typeck.TY_I32),
                                    .kw_true, .kw_false => typeck.TY_BOOL,
                                    .str_lit, .raw_str_lit => try self.tctx.internRef(self.gpa, typeck.TY_STR, false),
                                    else => typeck.TY_ERROR,
                                };
                            }
                            break :blk try self.hintReceiverType(source, stmts, n) orelse typeck.TY_ERROR;
                        };
                        if (ty == typeck.TY_ERROR) break;
                        types[i] = ty;
                    } else {
                        if (once_set) return try self.tctx.internOnce(self.gpa, types[0]);
                        if (push) return try self.tctx.internVec(self.gpa, types[0]);
                        if (kind == .set) return try self.tctx.internSet(self.gpa, types[0]);
                        return try self.tctx.internMap(self.gpa, types[0], types[1]);
                    }
                } else if (receiver == var_sym and args.len == 1 and std.mem.eql(u8, mname, "copy_from_slice")) {
                    var source_node = args[0];
                    if (tags[source_node] == .expr_unary) source_node = lhss[source_node];
                    if (tags[source_node] == .expr_index) source_node = lhss[source_node];
                    if (self.lookupLocal(try self.localPathSym(source_node))) |local| {
                        const ty = self.tctx.derefAll(local.ty);
                        elem_ty = self.tctx.sliceElemType(local.ty);
                        if (ty < self.tctx.types.len) {
                            const tag = self.tctx.types.items(.tag)[ty];
                            if (tag == .array or tag == .vec_ty) elem_ty = self.tctx.types.items(.a)[ty];
                        }
                        if (kind == .other and elem_ty != null) {
                            if (view_fallback == null) view_fallback = try self.tctx.internSlice(self.gpa, elem_ty.?);
                            elem_ty = null;
                        }
                    }
                } else {
                    for (args, 1..) |arg, ai| {
                        const borrowed = tags[arg] == .expr_unary and self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[arg]] == .amp;
                        if (try self.argumentLocal(kind, if (borrowed) lhss[arg] else arg) != var_sym) continue;
                        const recv_ty = try self.hintReceiverType(recv, stmts, n) orelse typeck.TY_ERROR;
                        // Built-in Cell methods have no nominal method signature.
                        const cell = self.tctx.derefAll(recv_ty);
                        if (recv == lhss[n] and args.len == 1 and cell < self.tctx.types.len and
                            self.tctx.types.items(.tag)[cell] == .cell_ty and self.tctx.types.items(.b)[cell] == 0 and
                            (std.mem.eql(u8, mname, "replace") or std.mem.eql(u8, mname, "set")))
                        {
                            const inner = self.tctx.types.items(.a)[cell];
                            if (!borrowed) return inner;
                            switch (self.tctx.types.items(.tag)[inner]) {
                                .ref_imm, .ref_mut => return self.tctx.derefType(inner),
                                else => continue,
                            }
                        }
                        const resolved_item = if (self.tctx.structNameSym(recv_ty)) |owner|
                            self.lookupReceiverMethod(cell, owner, try self.ws.interner.intern(self.gpa, mname))
                        else
                            null;
                        if (kind == .array or kind == .empty_array) {
                            if (self.arrayArgumentHint(kind, resolved_item, mname, ai, 1)) |hint| return hint;
                            continue;
                        }
                        const item = resolved_item orelse break;
                        const sig = self.tctx.fn_sigs.get(item) orelse break;
                        const params = self.tctx.fnSigParams(sig);
                        if (ai >= params.len) break;
                        const ty = params[ai].ty;
                        if (kind == .vector and borrowed) {
                            if (self.tctx.sliceElemType(ty)) |elem| {
                                const tag = self.tctx.types.items(.tag)[elem];
                                if (tag == .generic_param or tag == .type_var) continue;
                            }
                        }
                        const target = if (borrowed) self.tctx.derefAll(ty) else ty;
                        if (target == typeck.TY_ERROR or target >= self.tctx.types.len) continue;
                        const target_tag = self.tctx.types.items(.tag)[target];
                        if (target == typeck.TY_STR or target == typeck.TY_SLICE_U8 or target_tag == .slice) {
                            if (kind == .vector) {
                                if (self.tctx.sliceElemType(target)) |selem| {
                                    elem_ty = selem;
                                    break;
                                }
                            }
                            if (kind == .other) {
                                if (view_fallback == null) view_fallback = target;
                                continue;
                            }
                        }
                        if (FnLowerer.typeHasParam(self.tctx, target)) continue;
                        return target;
                    }
                }
            },
            .expr_macro_call => {
                // Reuse call inference for every argument of qualified calls
                // inside assertions, including borrowed const-generic arrays.
                var bang = a.nodes.items(.main_tok)[n];
                const end = rhss[n];
                const ttags = self.lexed().tokens.items(.tag);
                while (bang < end and ttags[bang] != .bang) bang += 1;
                if (bang + 3 >= end) continue;
                var ti = bang + 2;
                while (ti < end and !(ttags[ti] == .ident and std.mem.eql(u8, self.tokSlice(ti), target_name))) ti += 1;
                if (ti == end) continue;
                var parsed = try parser.parseExprsFromTokens(self.gpa, self.src(), &self.lexed().tokens, bang + 2, end - 1, &self.ast().cfg_env);
                defer parsed.deinit(self.gpa);
                if (parsed.ast.summary.error_count != 0) continue;
                const outer_ast = self.macro_ast;
                self.macro_ast = &parsed.ast;
                defer self.macro_ast = outer_ast;
                if (try self.inferLocalUses(var_sym, kind, parsed.args.items, closure_params)) |ty| return ty;
                // A fixed-size return can constrain the other operand even
                // when the method receiver is declared inside the loop.
                if (parsed.args.items.len >= 2 and bang > 0 and std.mem.eql(u8, self.tokSlice(bang - 1), "assert_eq")) {
                    const operands = parsed.args.items[0..2];
                    for (operands, 0..) |operand, i| {
                        const call = operands[1 - i];
                        const mtags = parsed.ast.nodes.items(.tag);
                        const wrapped = mtags[operand] == .expr_call;
                        if (wrapped) {
                            const ctor = parsed.ast.nodes.items(.lhs)[operand];
                            const payload = parsed.ast.callArgs(operand);
                            if (mtags[ctor] != .expr_path or payload.len != 1 or
                                !std.mem.eql(u8, self.tokSlice(parsed.ast.nodes.items(.main_tok)[ctor]), "Ok") or
                                try self.localPathSym(payload[0]) != var_sym) continue;
                        } else if (try self.localPathSym(operand) != var_sym) continue;
                        if (mtags[call] != .expr_call) continue;
                        const callee = parsed.ast.nodes.items(.lhs)[call];
                        if (mtags[callee] != .expr_path) continue;
                        const path = self.collectPathSegments(parsed.ast.nodes.items(.lhs)[callee], parsed.ast.nodes.items(.rhs)[callee]);
                        const item = try self.hintCallItem(path) orelse continue;
                        const sig = self.tctx.fn_sigs.get(item) orelse continue;
                        var ty = sig.ret_ty;
                        if (wrapped) {
                            if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .result_ty) continue;
                            ty = self.tctx.types.items(.a)[ty];
                        }
                        if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .array and
                            self.tctx.types.items(.b)[ty] != 0) return ty;
                    }
                }
            },
            else => {},
        }
        try pushNodeChildren(self.gpa, a, n, lhss[n], rhss[n], &stack);
    }
    if (elem_ty) |et| {
        if (kind == .vector) return try self.tctx.internVec(self.gpa, et);
        return try self.tctx.internSlice(self.gpa, et);
    }
    return view_fallback;
}

// Iterator lowering pushes the loop context just before entering its body.
const PendingForLabel = struct {
    body_node: NodeIndex = parser.null_node,
    label: []const u8 = "",
    loop_depth: usize = 0,
};
threadlocal var pending_for_label: PendingForLabel = .{};

pub fn lowerBlock(self: *FnLowerer, block_node: NodeIndex) anyerror!Val {
    const pending = &pending_for_label;
    if (pending.label.len > 0 and block_node == pending.body_node and
        self.loops.items.len == pending.loop_depth + 1 and
        self.loops.items[pending.loop_depth].label.len == 0)
    {
        self.loops.items[pending.loop_depth].label = pending.label;
        pending.label = "";
    }
    return self.lowerBlockWithHint(block_node, typeck.TY_ERROR);
}

// A separately lowered local function or constant starts outside its lexical stack.
pub fn bindEnclosingItems(self: *FnLowerer, block: NodeIndex) !void {
    var chain: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer chain.deinit(self.gpa);
    var current = block;
    while (self.res.block_parents.get(.{ .file = self.file_id, .node = current })) |parent| {
        try chain.append(self.gpa, current);
        current = parent;
    }
    try self.bindBlockItems(current);
    while (chain.pop()) |child| try self.bindBlockItems(child);
}

// Imports and local items share one lexical stack so the
// innermost declaration wins regardless of how it was introduced.
pub fn bindBlockItems(self: *FnLowerer, block: NodeIndex) !void {
    const a = self.ast();
    var globs: std.ArrayListUnmanaged(ItemId) = .empty;
    defer globs.deinit(self.gpa);
    const stmts = a.extra_data.items[a.nodes.items(.lhs)[block]..a.nodes.items(.rhs)[block]];
    for (stmts) |stmt| {
        if (a.nodes.items(.tag)[stmt] != .stmt_item) continue;
        const item = a.nodes.items(.lhs)[stmt];
        if (item == parser.null_node) continue;
        if (self.macro_ast == null) {
            const members: []const NodeIndex = if (a.nodes.items(.tag)[item] == .item_foreign_mod)
                a.extra_data.items[a.nodes.items(.lhs)[item]..a.nodes.items(.rhs)[item]]
            else
                &.{item};
            for (members) |member| {
                const id = self.res.item_by_node.get(.{ .file = self.file_id, .node = member }) orelse continue;
                self.subst.block = block;
                try self.use_aliases.append(self.gpa, .{ .name = self.res.items.items(.name)[id], .target = .{ .item = id } });
            }
        }
        if (a.nodes.items(.tag)[item] != .item_use) continue;
        if (self.macro_ast == null) self.subst.block = block;
        try resolve.collectBlockUse(self.gpa, self.ws, self.res, self.file_id, self.scope, a.nodes.items(.lhs)[item], a.nodes.items(.rhs)[item], &self.use_aliases, &globs);
    }
    for (globs.items) |item| {
        const ty = self.tctx.item_to_type.get(item) orelse return error.UnsupportedConstruct;
        try self.local_glob_enums.append(self.gpa, ty);
    }
}

fn lowerStatement(self: *FnLowerer, block_node: NodeIndex, hint_ty: TypeId, stmts: []const NodeIndex, idx: usize, returned: anytype) anyerror!Val {
    const a = self.ast();
    const stmt = stmts[idx];
    var last_val: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
    const stag = a.nodes.items(.tag)[stmt];
    const is_last = (idx + 1 == stmts.len);
    errdefer self.reportLocation(stmt);
    switch (stag) {
        .stmt_let => {
            const info = a.letInfo(stmt);
            const decl_ty: TypeId = if (info.ty != parser.null_node)
                try resolveLowerTypeInAst(self.ast(), self.gpa, self.ws, self.res, self.tctx, self.file_id, info.ty, &self.localSubst())
            else
                typeck.TY_ERROR;
            var init_hint = decl_ty;
            if (info.ty == parser.null_node and init_hint == typeck.TY_ERROR and info.init_expr != parser.null_node) {
                const itag = a.nodes.items(.tag)[info.init_expr];
                const var_sym = try typeck.extractPatNameInAst(self.ast(), self.gpa, self.ws, self.file_id, info.pat);
                if (var_sym != .empty) {
                    if (returned.get(var_sym)) |binding| {
                        if (binding.stmt == stmt) init_hint = binding.ty;
                    }
                    if (init_hint == typeck.TY_ERROR and itag == .expr_path) {
                        const ps = a.nodes.items(.lhs)[info.init_expr];
                        const pe = a.nodes.items(.rhs)[info.init_expr];
                        if (pe > ps and std.mem.eql(u8, self.tokSlice(pe - 1), "None")) {
                            init_hint = try self.inferNoneOptionHint(var_sym, stmts[idx + 1 ..]) orelse
                                try self.tctx.internOption(self.gpa, typeck.TY_ERROR);
                        }
                    } else if (init_hint == typeck.TY_ERROR and try self.needsLocalHint(info.init_expr)) {
                        if (try self.inferLocalInitHint(var_sym, info.init_expr, stmts[idx + 1 ..])) |inferred| init_hint = inferred;
                    }
                } else if ((itag == .expr_call or itag == .expr_if) and a.nodes.items(.tag)[info.pat] == .pat_tuple and returned.count() != 0) {
                    const pats = a.extra_data.items[a.nodes.items(.lhs)[info.pat]..a.nodes.items(.rhs)[info.pat]];
                    const hints = try self.gpa.alloc(TypeId, pats.len);
                    defer self.gpa.free(hints);
                    @memset(hints, typeck.TY_ERROR);
                    var inferred = false;
                    for (pats, hints) |pat, *hint| {
                        const name = try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, pat);
                        const binding = returned.get(name) orelse continue;
                        if (binding.stmt != stmt) continue;
                        hint.* = binding.ty;
                        inferred = true;
                    }
                    if (inferred) init_hint = try self.tctx.internTuple(self.gpa, hints);
                } else if (itag == .expr_tuple and a.nodes.items(.tag)[info.pat] == .pat_tuple) {
                    const pats = a.extra_data.items[a.nodes.items(.lhs)[info.pat]..a.nodes.items(.rhs)[info.pat]];
                    const elems = a.extra_data.items[a.nodes.items(.lhs)[info.init_expr]..a.nodes.items(.rhs)[info.init_expr]];
                    if (pats.len == elems.len) {
                        const hints = try self.gpa.alloc(TypeId, elems.len);
                        defer self.gpa.free(hints);
                        @memset(hints, typeck.TY_ERROR);
                        var inferred_any = false;
                        for (pats, elems, hints) |pat, elem, *hint| {
                            if (!try self.needsLocalHint(elem)) continue;
                            const sym = try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, pat);
                            if (sym == .empty) continue;
                            hint.* = try self.inferLocalInitHint(sym, elem, stmts[idx + 1 ..]) orelse continue;
                            inferred_any = true;
                        }
                        if (inferred_any) init_hint = try self.tctx.internTuple(self.gpa, hints);
                    }
                }
            }
            const saved_binding = self.lock_binding;
            defer self.lock_binding = saved_binding;
            self.lock_binding = info.init_expr;
            if (info.init_expr != parser.null_node and a.nodes.items(.tag)[info.init_expr] == .expr_method_call) {
                const method = self.tokSlice(a.nodes.items(.main_tok)[info.init_expr]);
                if (std.mem.eql(u8, method, "unwrap") or std.mem.eql(u8, method, "expect"))
                    self.lock_binding = a.nodes.items(.lhs)[info.init_expr];
            }
            // A let initializer borrowing through a temporary extends its lifetime.
            if (info.init_expr != parser.null_node and a.nodes.items(.tag)[info.init_expr] == .expr_unary and
                self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[info.init_expr]] == .amp)
            {
                const target = a.nodes.items(.lhs)[info.init_expr];
                if (a.nodes.items(.tag)[target] == .expr_unary and
                    self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[target]] == .star)
                    self.lock_binding = a.nodes.items(.lhs)[target];
            }
            if (a.nodes.items(.tag)[info.pat] == .pat_wild) self.lock_binding = parser.null_node;
            const init_val: Val = if (info.init_expr != parser.null_node)
                try self.lowerExprWithHint(info.init_expr, init_hint)
            else blk: {
                const ty = decl_ty;
                if (ty != typeck.TY_ERROR and self.tctx.isAggregate(ty)) {
                    const l = self.tctx.layoutOf(ty);
                    const slot = try self.emitEntryAlloca(l.size, l.@"align");
                    break :blk Val{ .kind = .agg_ptr, .ty = ty, .val = slot };
                }
                if (ty != typeck.TY_ERROR and isPairType(self.tctx, ty)) {
                    const z = try self.b.constU64(0);
                    break :blk Val{ .kind = pairKind(self.tctx, ty), .ty = ty, .val = z, .len = z };
                }
                break :blk Val{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(0) };
            };
            if (!self.isTerminated()) {
                const types = &self.tctx.types;
                const kind = types.items(.tag)[decl_ty];
                const inferred = switch (kind) {
                    .ref_imm, .ref_mut => init_val.kind == .slice and self.sliceElemHint(decl_ty) == typeck.TY_ERROR,
                    .vec_ty, .set_ty => types.items(.a)[decl_ty] == typeck.TY_ERROR,
                    .map_ty => types.items(.a)[decl_ty] == typeck.TY_ERROR and types.items(.b)[decl_ty] == typeck.TY_ERROR,
                    else => false,
                };
                const binding_ty = if (inferred and init_val.ty < types.len and types.items(.tag)[init_val.ty] == kind) init_val.ty else decl_ty;
                if (info.else_block != parser.null_node and !(self.recovering and init_val.ty == typeck.TY_ERROR)) {
                    if (try self.emitPatCondition(info.pat, init_val)) |matched| {
                        const match_blk = try self.b.createBlock();
                        const else_blk = try self.b.createBlock();
                        try self.b.branch(matched, match_blk, else_blk);

                        self.b.switchToBlock(else_blk);
                        try self.b.sealBlock(else_blk);
                        _ = try self.lowerBlock(info.else_block);
                        if (!self.isTerminated()) try self.emitTrap(101);

                        self.b.switchToBlock(match_blk);
                        try self.b.sealBlock(match_blk);
                    }
                }
                const first_local = self.locals.items.len;
                if (a.nodes.items(.tag)[info.pat] == .pat_ident) {
                    const flags = a.nodes.items(.rhs)[info.pat];
                    if (flags == parser.null_node or flags & 2 == 0) try self.consumeLocal(info.init_expr, .move);
                } else if (a.nodes.items(.tag)[info.pat] == .pat_path) try self.consumeLocal(info.init_expr, .move);
                try self.bindPattern(info.pat, init_val, binding_ty);
                try self.trackBindings(first_local, info.init_expr != parser.null_node, .local);
            }
            last_val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
        },
        .stmt_expr_semi, .stmt_expr => {
            const expr = a.nodes.items(.lhs)[stmt];
            const tail = is_last and a.nodes.items(.tag)[stmt] == .stmt_expr;
            // A deferred initializer gets the same use-site constraints as
            // a let initializer, including inside a conditional branch.
            if (a.nodes.items(.tag)[expr] == .expr_assign and
                self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[expr]] == .eq)
            {
                const target = a.nodes.items(.lhs)[expr];
                const init = a.nodes.items(.rhs)[expr];
                const sym = try self.localPathSym(target);
                if (sym != .empty) {
                    if (self.lookupLocal(sym)) |local| {
                        if (local.ty == typeck.TY_ERROR and try self.needsLocalHint(init)) {
                            if (try self.inferLocalInitHint(sym, init, stmts[idx + 1 ..])) |hint| {
                                const value = try self.lowerExprWithHint(init, hint);
                                return self.assignPlace(.eq, target, .{ .value = value });
                            }
                        }
                    }
                }
            }
            const discard_range = !tail and a.nodes.items(.tag)[expr] == .expr_method_call and blk: {
                const name = self.tokSlice(a.nodes.items(.main_tok)[expr]);
                break :blk std.mem.eql(u8, name, "drain") or std.mem.eql(u8, name, "splice");
            };
            // An earlier return can establish the closure's result type before its tail.
            const tail_hint = if (self.inline_exit) |exit|
                if (exit.body == block_node and hint_ty == typeck.TY_ERROR) exit.ty else hint_ty
            else
                hint_ty;
            const v = try self.lowerExprWithHint(expr, if (tail) tail_hint else if (discard_range) typeck.TY_VOID else typeck.TY_ERROR);
            if (tail) try self.consumeLocal(expr, .move);
            if (tail) last_val = v else last_val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
        },
        .stmt_item => {
            const item_node = a.nodes.items(.lhs)[stmt];
            if (self.macro_ast != null and item_node != parser.null_node and a.nodes.items(.tag)[item_node] == .item_const) {
                const kw_tok = a.nodes.items(.main_tok)[item_node];
                const tok_tags = self.lexed().tokens.items(.tag);
                var name_tok = kw_tok + 1;
                if (name_tok < tok_tags.len and tok_tags[name_tok] == .kw_mut) name_tok += 1;
                if (name_tok < tok_tags.len) {
                    const cname = try self.ws.interner.intern(self.gpa, self.tokSlice(name_tok));
                    const ty_node = a.nodes.items(.lhs)[item_node];
                    const init_expr = a.nodes.items(.rhs)[item_node];
                    const decl_ty: TypeId = if (ty_node != parser.null_node)
                        try resolveLowerTypeInAst(self.ast(), self.gpa, self.ws, self.res, self.tctx, self.file_id, ty_node, &self.localSubst())
                    else
                        typeck.TY_ERROR;
                    if (init_expr != parser.null_node) {
                        const cval = try self.lowerExprWithHint(init_expr, decl_ty);
                        try self.bindVal(cname, cval, decl_ty);
                    }
                }
            }
            last_val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
        },
        .inner_attr => {
            last_val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
        },
        else => {},
    }
    return last_val;
}

pub fn lowerBlockWithHint(self: *FnLowerer, block_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    const saved_locals = self.locals.items.len;
    defer self.locals.shrinkRetainingCapacity(saved_locals);

    const a = self.ast();
    const span_s = a.nodes.items(.lhs)[block_node];
    const span_e = a.nodes.items(.rhs)[block_node];
    const stmts = a.extra_data.items[span_s..span_e];

    // Item visibility spans the entire block, even before the use statement.
    const saved_block = self.subst.block;
    defer self.subst.block = saved_block;
    const saved_uses = self.use_aliases.items.len;
    defer self.use_aliases.shrinkRetainingCapacity(saved_uses);
    const saved_globs = self.local_glob_enums.items.len;
    defer self.local_glob_enums.shrinkRetainingCapacity(saved_globs);
    try self.bindBlockItems(block_node);

    // Propagate the expected tail type back to the binding returned
    // by this block. Only the last binding of a shadowed name is visible.
    const TailBinding = struct { ty: TypeId, stmt: NodeIndex = parser.null_node };
    var returned: std.AutoHashMapUnmanaged(SymId, TailBinding) = .empty;
    defer returned.deinit(self.gpa);
    if (hint_ty < self.tctx.types.len and hint_ty != typeck.TY_ERROR and stmts.len != 0) {
        const tail = stmts[stmts.len - 1];
        if (a.nodes.items(.tag)[tail] == .stmt_expr) {
            var expr = a.nodes.items(.lhs)[tail];
            var expected = hint_ty;
            const tag = self.tctx.types.items(.tag)[expected];
            if ((tag == .option_ty or tag == .result_ty) and a.nodes.items(.tag)[expr] == .expr_call) {
                const callee = try self.localPathSym(a.nodes.items(.lhs)[expr]);
                const args = a.callArgs(expr);
                const ctor: []const u8 = if (tag == .option_ty) "Some" else "Ok";
                if (args.len == 1 and callee != .empty and std.mem.eql(u8, self.ws.interner.get(callee), ctor)) {
                    expr = args[0];
                    expected = self.tctx.types.items(.a)[expected];
                }
            }
            const struct_tail = a.nodes.items(.tag)[expr] == .expr_struct_lit;
            if (struct_tail and self.tctx.types.items(.tag)[expected] == .struct_ty) {
                for (a.extra_data.items[a.nodes.items(.lhs)[expr]..a.nodes.items(.rhs)[expr]]) |field| {
                    if (a.nodes.items(.tag)[field] != .expr_struct_field) continue;
                    const key = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[field]));
                    const init = a.nodes.items(.rhs)[field];
                    const name = if (init == parser.null_node) key else try self.localPathSym(init);
                    if (name == .empty) continue;
                    const loc = self.tctx.lookupStructField(expected, key) orelse continue;
                    try returned.put(self.gpa, name, .{ .ty = loc.ty });
                }
            } else if (a.nodes.items(.tag)[expr] == .expr_tuple) {
                const elems = a.extra_data.items[a.nodes.items(.lhs)[expr]..a.nodes.items(.rhs)[expr]];
                for (elems, 0..) |elem, i| {
                    const name = try self.localPathSym(elem);
                    if (name == .empty) continue;
                    const field = self.tupleField(expected, @intCast(i)) orelse continue;
                    try returned.put(self.gpa, name, .{ .ty = field.ty });
                }
            } else {
                const name = try self.localPathSym(expr);
                if (name != .empty) try returned.put(self.gpa, name, .{ .ty = expected });
            }
            if (returned.count() != 0) {
                for (stmts) |stmt| {
                    if (a.nodes.items(.tag)[stmt] != .stmt_let) continue;
                    const pat = a.letInfo(stmt).pat;
                    if (a.nodes.items(.tag)[pat] == .pat_tuple) {
                        for (a.extra_data.items[a.nodes.items(.lhs)[pat]..a.nodes.items(.rhs)[pat]]) |part| {
                            const name = try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, part);
                            if (returned.getPtr(name)) |binding| binding.stmt = stmt;
                        }
                        continue;
                    }
                    const sym = try typeck.extractPatNameInAst(self.ast(), self.gpa, self.ws, self.file_id, pat);
                    // Direct initializers use inferLocalUses. A block can hide a
                    // generic constructor whose arguments do not determine its layout.
                    const init = a.letInfo(stmt).init_expr;
                    const block_init = init != parser.null_node and a.nodes.items(.tag)[init] == .expr_block;
                    if (returned.getPtr(sym)) |binding| binding.stmt = if (struct_tail and !block_init) parser.null_node else stmt;
                }
            }
        }
    }

    const lock_start = self.held_locks.items.len;
    defer self.held_locks.shrinkRetainingCapacity(lock_start);
    var last_val: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
    for (stmts, 0..) |stmt, idx| {
        if (a.cfg_disabled_nodes.contains(stmt)) continue;
        if (self.isTerminated()) break;
        const statement_start = self.held_locks.items.len;
        last_val = lowerStatement(self, block_node, hint_ty, stmts, idx, &returned) catch |err| blk: {
            if (!try self.recordRecoveredError(err, stmt)) return err;
            const poison = try self.poisonVal();
            if (a.nodes.items(.tag)[stmt] == .stmt_let and !self.isTerminated()) try self.bindPattern(a.letInfo(stmt).pat, poison, typeck.TY_ERROR);
            break :blk poison;
        };
        if (!self.isTerminated()) {
            var end = self.held_locks.items.len;
            while (end > statement_start) {
                end -= 1;
                if (self.held_locks.items[end].binding == null) {
                    try self.releaseGuard(end);
                    _ = self.held_locks.orderedRemove(end);
                }
            }
        }
    }
    if (!self.isTerminated()) {
        last_val = try self.moveFileTail(last_val, lock_start);
        try self.releaseLocks(lock_start, 0);
    }
    return self.coercePair(last_val, hint_ty);
}

// =========================================================================
// Expression Lowering
// =========================================================================

pub fn lowerExpr(self: *FnLowerer, node: NodeIndex) anyerror!Val {
    return self.lowerExprWithHint(node, typeck.TY_ERROR);
}

pub fn lowerExprWithHint(self: *FnLowerer, node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    // Nested expressions must not consume the outer receiver.
    const saved_place = method_recv_place;
    method_recv_place = .{};
    defer method_recv_place = saved_place;
    return lowerExprWithHintImpl(self, node, hint_ty) catch |err| {
        if (try self.recordRecoveredError(err, node)) return self.poisonVal();
        return err;
    };
}

// Tuple constructors have a field type but no function signature for mapInputHint.
fn mapConstructorInput(self: *FnLowerer, node: NodeIndex, recv: NodeIndex, hint: TypeId) !?TypeId {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    if (tags[recv] != .expr_call and tags[recv] != .expr_method_call) return null;
    const args = a.methodCallArgs(node);
    if (args.len != 1 or tags[args[0]] != .expr_path) return null;
    const path = self.collectPathSegments(a.nodes.items(.lhs)[args[0]], a.nodes.items(.rhs)[args[0]]);
    if (path.len == 0) return null;
    const tc = self.tctx;
    const output = if (hint < tc.types.len and tc.types.items(.tag)[hint] == .result_ty) tc.types.items(.a)[hint] else typeck.TY_ERROR;
    const leaf = self.tokSlice(path.toks[path.len - 1]);
    const ty = if (path.len == 1) blk: {
        if (self.lookupLocal(try self.ws.interner.intern(self.gpa, leaf)) != null) return null;
        break :blk try self.tupleConstructorType(leaf, output);
    } else blk: {
        const scope = try self.moduleScope(path.toks[0 .. path.len - 1]) orelse return null;
        const item = self.res.scopedType(scope, try self.ws.interner.intern(self.gpa, leaf)) orelse return null;
        break :blk self.constructorType(item, output);
    };
    if (ty >= tc.types.len or tc.types.items(.tag)[ty] != .struct_ty) return null;
    const sid = tc.types.items(.a)[ty];
    if (!tc.structs.items(.is_tuple)[sid] or tc.structs.items(.field_len)[sid] != 1) return null;
    const field = tc.lookupStructFieldByIndex(ty, 0) orelse return null;
    if (field.ty == typeck.TY_ERROR or field.ty >= tc.types.len or tc.types.items(.tag)[field.ty] != .array) return null;
    return field.ty;
}

fn lowerExprWithHintImpl(self: *FnLowerer, node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    errdefer self.reportLocation(node);
    if (node == parser.null_node or self.isTerminated()) {
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    const a = self.ast();
    const tag = a.nodes.items(.tag)[node];
    const main_tok = a.nodes.items(.main_tok)[node];
    const lhs = a.nodes.items(.lhs)[node];
    const rhs = a.nodes.items(.rhs)[node];

    switch (tag) {
        .expr_block => return self.lowerBlockWithHint(node, hint_ty),
        .expr_unsafe_block, .expr_const_block, .expr_try_block => return self.lowerBlockWithHint(lhs, hint_ty),
        .expr_paren => return self.lowerExprWithHint(lhs, hint_ty),
        .expr_literal => return self.lowerLiteral(main_tok, hint_ty),
        .expr_path => {
            if (self.parsePathTarget(node, hint_ty)) |target| {
                // Function items carry their identity in the monomorphized callable type.
                const id: u32 = @intCast(self.out.closures.items.len);
                const ty = try self.tctx.internClosure(self.gpa, id, typeck.TY_VOID);
                try self.out.closures.append(self.gpa, .{
                    .parse_target = target,
                    .file_id = self.file_id,
                    .node = node,
                    .self_ty = self.self_ty,
                    .subst = self.subst,
                    .env_struct_ty = typeck.TY_VOID,
                    .closure_ty = ty,
                });
                return .{ .kind = .agg_ptr, .ty = ty, .val = try self.emitEntryAlloca(8, 8) };
            }
            return self.lowerPathExpr(node, lhs, rhs, hint_ty);
        },
        .expr_unary => return self.lowerUnary(main_tok, lhs, rhs, hint_ty),
        .expr_binary => return self.lowerBinary(main_tok, lhs, rhs, hint_ty),
        .expr_assign => return self.lowerAssign(main_tok, lhs, rhs),
        .expr_cast => return self.lowerCast(lhs, rhs, hint_ty),
        .expr_try => return self.lowerTryExpr(lhs, hint_ty),
        .expr_closure => return self.lowerClosureExpr(node),
        .expr_call => {
            const sym = try self.localPathSym(lhs);
            if (sym != .empty and self.lookupLocal(sym) == null) {
                if (namedVariant(self, sym)) |found|
                    return self.lowerVariantCall(found.enum_ty, found.vloc, a.callArgs(node));
            }
            return self.lowerCall(node, lhs, hint_ty);
        },
        .expr_method_call => {
            if (try @import("call.zig").threadBuilderSpawn(self, node)) |spawned| return spawned;
            if (std.mem.eql(u8, self.tokSlice(main_tok), "extend")) {
                if (try lowerVecExtend(self, lhs, a.methodCallArgs(node))) |result| return result;
            }
            if (std.mem.eql(u8, self.tokSlice(main_tok), "then")) {
                const args = a.methodCallArgs(node);
                if (args.len == 1 and a.nodes.items(.tag)[args[0]] == .expr_path) {
                    const path = self.collectPathSegments(a.nodes.items(.lhs)[args[0]], a.nodes.items(.rhs)[args[0]]);
                    if (path.len >= 2 and std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "Instant") and
                        std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "now") and try self.scopedOwner(path) == null)
                    {
                        // The intrinsic has no function body. Read the clock only on Some.
                        const flag = try self.loadThroughRefs(try self.lowerExpr(lhs));
                        if (flag.ty != typeck.TY_BOOL) return error.UnsupportedConstruct;
                        const option = try self.emitOptionNone(try self.tctx.internOption(self.gpa, typeck.TY_INSTANT));
                        const present = try self.b.createBlock();
                        const done = try self.b.createBlock();
                        try self.b.branch(try self.toScalar(flag), present, done);
                        self.b.switchToBlock(present);
                        try self.b.sealBlock(present);
                        try self.b.store64(option.val, try self.nowNanos(), 8);
                        try self.b.store64(option.val, try self.b.constU64(1), 0);
                        try self.b.jump(done);
                        self.b.switchToBlock(done);
                        try self.b.sealBlock(done);
                        return option;
                    }
                }
            }
            if (std.mem.eql(u8, self.tokSlice(main_tok), "map")) {
                if (try mapConstructorInput(self, node, lhs, hint_ty)) |input| {
                    const recv_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
                        try self.tctx.internOption(self.gpa, input)
                    else
                        try self.tctx.internResult(self.gpa, input, typeck.TY_ERROR);
                    const recv = try self.lowerExprWithHint(lhs, recv_hint);
                    if (self.recovering and recv.ty == typeck.TY_ERROR) return self.poisonVal();
                    return self.dispatchMethod(node, lhs, "map", hint_ty, recv, null, 0);
                }
            }
            const res = try self.lowerMethodCall(node, main_tok, lhs, hint_ty);
            if (a.methodCallArgs(node).len == 0 and std.mem.eql(u8, self.tokSlice(main_tok), "borrow"))
                return lowerBorrowDeref(self, res, hint_ty);
            return res;
        },
        .expr_field => return self.lowerFieldExpr(main_tok, lhs),
        .expr_index => return self.lowerIndexExpr(lhs, rhs),
        .expr_struct_lit => return self.lowerStructLit(main_tok, lhs, rhs, hint_ty),
        .expr_array => return self.lowerArrayLit(lhs, rhs, hint_ty),
        .expr_array_repeat => return self.lowerArrayRepeat(lhs, rhs, hint_ty),
        .expr_tuple => {
            if (lhs == rhs) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            const elems = a.extra_data.items[lhs..rhs];
            const hinted = hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .tuple and
                self.tctx.types.items(.b)[hint_ty] == elems.len;
            const vals = try self.gpa.alloc(Val, elems.len);
            defer self.gpa.free(vals);
            const tys = try self.gpa.alloc(TypeId, elems.len);
            defer self.gpa.free(tys);
            for (elems, 0..) |node_idx, i| {
                const field = if (hinted) self.tupleField(hint_ty, @intCast(i)) else null;
                vals[i] = try self.lowerExprWithHint(node_idx, if (field) |f| f.ty else typeck.TY_ERROR);
                if (field) |f| {
                    if (isPairType(self.tctx, f.ty) and !typeHasUnknown(self.tctx, f.ty)) vals[i] = try self.coercePair(vals[i], f.ty);
                    if (self.tctx.isInt(f.ty) and self.tctx.isInt(vals[i].ty) and f.ty != vals[i].ty) {
                        const s = try self.toScalar(vals[i]);
                        vals[i] = .{
                            .kind = .scalar,
                            .ty = f.ty,
                            .val = if (self.tctx.isSigned(vals[i].ty)) try self.signExtendFromType(s, vals[i].ty) else try self.maskToWidth(s, vals[i].ty),
                        };
                    }
                }
                tys[i] = vals[i].ty;
            }
            const ty = try self.tctx.internTuple(self.gpa, tys);
            const layout = self.tctx.layoutOf(ty);
            const ptr = try self.emitEntryAlloca(layout.size, layout.@"align");
            for (vals, 0..) |v, i| {
                const field = self.tupleField(ty, @intCast(i)) orelse return error.UnsupportedConstruct;
                try self.emitStoreTyped(ptr, field.offset, field.ty, v);
            }
            return .{ .kind = .agg_ptr, .ty = ty, .val = ptr };
        },
        .expr_range => {
            const inclusive = self.lexed().tokens.items(.tag)[main_tok] == .dot_dot_eq;
            if (inclusive and rhs == parser.null_node) return error.UnsupportedConstruct;
            const shape: typeck.RangeKind = if (lhs == parser.null_node)
                (if (rhs == parser.null_node) .full else if (inclusive) .to_inclusive else .to)
            else if (rhs == parser.null_node) .from else if (inclusive) .inclusive else .exclusive;
            const hint_elem = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .range_ty)
                self.tctx.types.items(.a)[hint_ty]
            else
                typeck.TY_ERROR;
            const lo: ?Val = if (shape.hasStart()) try self.lowerExprWithHint(lhs, hint_elem) else null;
            const hi_hint = if (hint_elem == typeck.TY_ERROR and lo != null) lo.?.ty else hint_elem;
            const hi: ?Val = if (shape.hasEnd()) try self.lowerExprWithHint(rhs, hi_hint) else null;
            const elem = if ((hi_hint == typeck.TY_ERROR or (hint_elem == typeck.TY_ERROR and hi_hint == typeck.TY_I64)) and hi != null)
                hi.?.ty
            else
                hi_hint;
            const range = try self.tctx.internRangeKind(self.gpa, elem, shape);
            const layout = self.tctx.layoutOf(range);
            const ptr = try self.emitEntryAlloca(layout.size, layout.@"align");
            for ([_]?Val{ lo, hi }, [_]u32{ 0, self.tctx.rangeStride(range) }) |endpoint, offset| {
                if (endpoint) |v| {
                    if (v.kind == .scalar and layout.size == 16 and elem != typeck.TY_F32)
                        try self.b.store64(ptr, v.val, offset)
                    else
                        try self.emitStoreTyped(ptr, offset, elem, v);
                } else try self.b.store64(ptr, try self.b.constU64(0), offset);
            }
            return .{ .kind = .agg_ptr, .ty = range, .val = ptr };
        },
        .expr_if => return self.lowerIfExpr(lhs, rhs, hint_ty),
        .expr_match => return self.lowerMatchExpr(lhs, rhs, hint_ty),
        .expr_while => return self.lowerWhileExpr(main_tok, lhs, rhs),
        .expr_for => {
            const lbl = self.loopLabel(main_tok);
            if (lbl.len == 0 or rhs <= lhs + 2) return self.lowerForExpr(main_tok, lhs, rhs);
            const saved = pending_for_label;
            defer pending_for_label = saved;
            pending_for_label = .{
                .body_node = a.extra_data.items[lhs + 2],
                .label = lbl,
                .loop_depth = self.loops.items.len,
            };
            return self.lowerForExpr(main_tok, lhs, rhs);
        },
        .expr_loop => return self.lowerLoopExpr(main_tok, lhs, hint_ty),
        .expr_return => {
            const ret_ty = if (self.inline_exit) |exit| exit.ty else self.abi.ret_ty;
            const rv: Val = if (lhs != parser.null_node)
                try self.lowerExprWithHint(lhs, ret_ty)
            else
                .{ .kind = .void_val, .ty = typeck.TY_VOID };
            try self.consumeLocal(lhs, .move);
            if (self.inline_exit) |exit| {
                if (!self.isTerminated()) try self.finishInlineReturn(exit, rv);
            } else try self.emitReturnVal(try self.coercePair(rv, ret_ty));
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        },
        .expr_break, .expr_continue => {
            if (self.loops.items.len > 0) {
                var loop_idx = self.loops.items.len - 1;
                if (main_tok + 1 < self.lexed().tokens.len and self.lexed().tokens.items(.tag)[main_tok + 1] == .lifetime) {
                    const target = self.tokSlice(main_tok + 1);
                    while (!std.mem.eql(u8, self.loops.items[loop_idx].label, target)) {
                        if (loop_idx == 0) return error.UnsupportedConstruct;
                        loop_idx -= 1;
                    }
                }
                if (tag == .expr_break and lhs != parser.null_node) {
                    const bv = try self.moveFileTail(try self.lowerExpr(lhs), 0);
                    try self.consumeLocal(lhs, .move);
                    const lctx = &self.loops.items[loop_idx];
                    if (lctx.break_var) |bvar| {
                        if (bv.kind == .void_val) {
                            if (self.isTerminated()) return bv;
                        } else {
                            try self.b.writeVar(bvar, self.b.current_block, bv.val);
                            if (isPairKind(bv.kind)) {
                                if (lctx.break_len_var == null) lctx.break_len_var = self.allocVarId();
                                try self.b.writeVar(lctx.break_len_var.?, self.b.current_block, bv.len);
                            }
                        }
                        lctx.break_kind = bv.kind;
                        lctx.break_ty = bv.ty;
                        lctx.has_break_val = true;
                    }
                }
                if (!self.isTerminated()) {
                    const lctx = self.loops.items[loop_idx];
                    const target_blk = if (tag == .expr_break) lctx.break_blk else lctx.continue_blk;
                    try self.releaseLocks(0, loop_idx + 1);
                    try self.b.jump(target_blk);
                }
            }
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        },
        .expr_macro_call => return self.lowerMacroExpr(node, main_tok, rhs, hint_ty),
        else => return .{ .kind = .void_val, .ty = typeck.TY_VOID },
    }
}

// Vec<T> constrains the source item through a type-preserving take adapter.
// Supply that hint before the producer defaults unsuffixed literals to i32.
fn lowerVecExtend(self: *FnLowerer, receiver: NodeIndex, args: []const NodeIndex) anyerror!?Val {
    if (args.len != 1) return null;
    const a = self.ast();
    const adapter = args[0];
    if (a.nodes.items(.tag)[adapter] != .expr_method_call or
        !std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[adapter]), "take") or
        a.methodCallArgs(adapter).len != 1) return null;
    const source = a.nodes.items(.lhs)[adapter];
    if (a.nodes.items(.tag)[source] != .expr_call) return null;
    const callee = a.nodes.items(.lhs)[source];
    if (a.nodes.items(.tag)[callee] != .expr_path) return null;
    const path = self.collectPathSegments(a.nodes.items(.lhs)[callee], a.nodes.items(.rhs)[callee]);
    if (path.len < 2 or !std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "iter")) return null;
    const name = self.tokSlice(path.toks[path.len - 1]);
    if (!std.mem.eql(u8, name, "repeat") and !std.mem.eql(u8, name, "once")) return null;
    const ty = self.tctx.derefAll(try self.hintReceiverType(receiver, &.{}, adapter) orelse return null);
    if (self.tctx.types.items(.tag)[ty] != .vec_ty or self.bufferElem(ty) == typeck.TY_ERROR) return null;
    const place = try self.lowerPlaceAddr(receiver, .receiver) orelse return error.UnsupportedConstruct;
    const dest = if (place.ty == ty)
        Val{ .kind = .agg_ptr, .ty = ty, .val = place.ptr }
    else
        try self.loadThroughRefs(try self.emitLoadTyped(place.ptr, 0, place.ty));
    const input = try self.lowerExprWithHint(source, ty);
    const taken = try self.iteratorMethod(input, "take", a.methodCallArgs(adapter), ty) orelse return error.UnsupportedConstruct;
    _ = try self.consumeIterator(try self.forIterator(taken), .{ .extend = dest }, typeck.TY_VOID);
    return Val{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub fn lowerTryExpr(self: *FnLowerer, inner_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    var inner_hint: TypeId = typeck.TY_ERROR;
    if (hint_ty != typeck.TY_ERROR and self.ast().nodes.items(.tag)[inner_node] == .expr_method_call and
        std.mem.eql(u8, self.tokSlice(self.ast().nodes.items(.main_tok)[inner_node]), "try_into"))
    {
        inner_hint = try self.tctx.internResult(self.gpa, hint_ty, typeck.TY_I64);
    } else if (hint_ty != typeck.TY_ERROR and self.abi.ret_ty < self.tctx.types.len) {
        const rtag = self.tctx.types.items(.tag)[self.abi.ret_ty];
        if (rtag == .result_ty) {
            inner_hint = try self.tctx.internResult(self.gpa, hint_ty, self.tctx.types.items(.b)[self.abi.ret_ty]);
        } else if (rtag == .option_ty) {
            inner_hint = try self.tctx.internOption(self.gpa, hint_ty);
        }
    }
    const inner = try self.lowerExprWithHint(inner_node, inner_hint);
    if (inner.ty >= self.tctx.types.len) return inner;
    const tag = self.tctx.types.items(.tag)[inner.ty];

    if (tag == .result_ty) {
        const ok_ty = self.tctx.types.items(.a)[inner.ty];
        const err_ty = self.tctx.types.items(.b)[inner.ty];
        const ptr = try self.toScalar(inner);
        const discr = try self.b.load64(ptr, 0);
        const z = try self.b.constU64(0);
        const is_ok = try self.b.cmp(.cmp_eq, discr, z);

        const ok_blk = try self.b.createBlock();
        const err_blk = try self.b.createBlock();
        try self.b.branch(is_ok, ok_blk, err_blk);

        self.b.switchToBlock(err_blk);
        try self.b.sealBlock(err_blk);
        const err_val = try self.emitLoadTyped(ptr, 8, err_ty);
        const ret_err = try self.emitResultErr(err_val, self.abi.ret_ty);
        try self.emitReturnVal(ret_err);

        self.b.switchToBlock(ok_blk);
        try self.b.sealBlock(ok_blk);
        if (ok_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        return self.emitLoadTyped(ptr, 8, ok_ty);
    }

    if (tag == .option_ty) {
        const inner_ty = self.tctx.types.items(.a)[inner.ty];
        const ptr = try self.toScalar(inner);
        const discr = try self.b.load64(ptr, 0);

        const some_blk = try self.b.createBlock();
        const none_blk = try self.b.createBlock();
        try self.b.branch(discr, some_blk, none_blk);

        self.b.switchToBlock(none_blk);
        try self.b.sealBlock(none_blk);
        if (self.inline_exit) |exit| {
            try self.finishInlineReturn(exit, try self.emitOptionNone(if (exit.ty == typeck.TY_ERROR) try self.tctx.internOption(self.gpa, typeck.TY_ERROR) else exit.ty));
        } else {
            try self.emitReturnVal(try self.emitOptionNone(self.abi.ret_ty));
        }

        self.b.switchToBlock(some_blk);
        try self.b.sealBlock(some_blk);
        if (inner_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        return self.emitLoadTyped(ptr, 8, inner_ty);
    }

    return inner;
}

/// Lowers a closure expression into a zero-cost stack-allocated environment struct!
pub fn lowerClosureExpr(self: *FnLowerer, closure_node: NodeIndex) anyerror!Val {
    const cinfo = self.ast().closureInfo(closure_node);

    // Collect all outer local names referenced inside this closure body (excluding closure's own params).
    var param_names: std.ArrayListUnmanaged(InferredBinding) = .empty;
    defer param_names.deinit(self.gpa);
    for (0..cinfo.param_count) |pi| {
        const pat = cinfo.param_pairs[pi * 2];
        try self.inferBindings(self.file_id, self.macro_ast, pat, typeck.TY_ERROR, &param_names);
    }

    var refs: std.AutoHashMapUnmanaged(SymId, void) = .empty;
    defer refs.deinit(self.gpa);
    try collectIdentRefsInSubtree(self.gpa, self.ws, self.file_id, self.ast(), cinfo.body, &refs);

    var cap_names: std.ArrayListUnmanaged(SymId) = .empty;
    defer cap_names.deinit(self.gpa);
    var cap_tys: std.ArrayListUnmanaged(TypeId) = .empty;
    defer cap_tys.deinit(self.gpa);
    var cap_fields: std.ArrayListUnmanaged(CaptureField) = .empty;
    errdefer cap_fields.deinit(self.gpa);
    var cap_vals: std.ArrayListUnmanaged(Val) = .empty;
    defer cap_vals.deinit(self.gpa);

    // Preserve deterministic capture order from outer `self.locals`.
    const explicit_move = self.lexed().tokens.items(.tag)[self.ast().nodes.items(.main_tok)[closure_node]] == .kw_move;
    var seen: std.AutoHashMapUnmanaged(SymId, void) = .empty;
    defer seen.deinit(self.gpa);
    var li = self.locals.items.len;
    capture_loop: while (li > 0) {
        li -= 1;
        const loc = self.locals.items[li];
        for (param_names.items) |binding| {
            if (binding.name == loc.name) continue :capture_loop;
        }
        if (!refs.contains(loc.name)) continue;
        if (seen.contains(loc.name)) continue;
        try seen.put(self.gpa, loc.name, {});

        // A by-value receiver consumes its binding even without an explicit
        // move. An escaping closure must not retain the iterator slot.
        const is_move_closure = explicit_move or blk: {
            const nodes = self.ast().nodes;
            if (nodes.items(.tag)[cinfo.body] != .expr_method_call or try self.localPathSym(nodes.items(.lhs)[cinfo.body]) != loc.name) break :blk false;
            const name = try self.ws.interner.intern(self.gpa, self.tokSlice(nodes.items(.main_tok)[cinfo.body]));
            const method = self.lookupReceiverMethod(loc.ty, .empty, name) orelse break :blk false;
            const file = self.res.items.items(.file_id)[method];
            const ast = &self.ws.files.items(.ast)[file];
            const params = ast.fnInfo(self.res.items.items(.ast_node)[method]).params;
            if (params.len == 0 or ast.nodes.items(.lhs)[params[0]] != parser.null_node) break :blk false;
            break :blk self.ws.files.items(.lexed)[file].tokens.items(.tag)[ast.nodes.items(.main_tok)[params[0]]] != .amp;
        };
        switch (loc.kind) {
            .scalar_slot => {
                if (is_move_closure) {
                    const v = try self.b.load64(loc.slot_a, 0);
                    try cap_names.append(self.gpa, loc.name);
                    try cap_tys.append(self.gpa, loc.ty);
                    try cap_fields.append(self.gpa, .{
                        .name = loc.name,
                        .ty = loc.ty,
                        .field_offset = 0,
                        .by_slot_ptr = false,
                        .is_pair = false,
                    });
                    try cap_vals.append(self.gpa, .{ .kind = .scalar, .ty = loc.ty, .val = v });
                } else {
                    // Store pointer to outer scalar slot (`*mut T`) so mutations propagate back!
                    const ptr_ty = try self.tctx.internPtr(self.gpa, loc.ty, true);
                    try cap_names.append(self.gpa, loc.name);
                    try cap_tys.append(self.gpa, ptr_ty);
                    try cap_fields.append(self.gpa, .{
                        .name = loc.name,
                        .ty = loc.ty,
                        .field_offset = 0,
                        .by_slot_ptr = true,
                        .is_pair = false,
                    });
                    try cap_vals.append(self.gpa, .{ .kind = .scalar, .ty = ptr_ty, .val = loc.slot_a });
                }
            },
            .slice_slot, .dyn_slot, .int128_slot => {
                if (is_move_closure) {
                    const pv = try self.b.load64(loc.slot_a, 0);
                    const lv = try self.b.load64(loc.slot_a, 8);
                    try cap_names.append(self.gpa, loc.name);
                    try cap_tys.append(self.gpa, loc.ty);
                    try cap_fields.append(self.gpa, .{
                        .name = loc.name,
                        .ty = loc.ty,
                        .field_offset = 0,
                        .by_slot_ptr = false,
                        .is_pair = true,
                    });
                    try cap_vals.append(self.gpa, .{ .kind = pairKind(self.tctx, loc.ty), .ty = loc.ty, .val = pv, .len = lv });
                } else {
                    const ptr_ty = try self.tctx.internPtr(self.gpa, loc.ty, true);
                    try cap_names.append(self.gpa, loc.name);
                    try cap_tys.append(self.gpa, ptr_ty);
                    try cap_fields.append(self.gpa, .{
                        .name = loc.name,
                        .ty = loc.ty,
                        .field_offset = 0,
                        .by_slot_ptr = true,
                        .is_pair = true,
                    });
                    try cap_vals.append(self.gpa, .{ .kind = .scalar, .ty = ptr_ty, .val = loc.slot_a });
                }
            },
            .agg_slot => {
                // A moved aggregate must survive the factory's stack frame.
                const field_ty = if (is_move_closure) loc.ty else try self.tctx.internPtr(self.gpa, loc.ty, true);
                try cap_names.append(self.gpa, loc.name);
                try cap_tys.append(self.gpa, field_ty);
                try cap_fields.append(self.gpa, .{
                    .name = loc.name,
                    .ty = loc.ty,
                    .field_offset = 0,
                    .by_slot_ptr = !is_move_closure,
                    .is_pair = false,
                });
                try cap_vals.append(self.gpa, .{ .kind = if (is_move_closure) .agg_ptr else .scalar, .ty = field_ty, .val = loc.slot_a });
            },
            .scalar_var => {
                const v = try self.b.readVar(loc.slot_a, self.b.current_block);
                try cap_names.append(self.gpa, loc.name);
                try cap_tys.append(self.gpa, loc.ty);
                try cap_fields.append(self.gpa, .{
                    .name = loc.name,
                    .ty = loc.ty,
                    .field_offset = 0,
                    .by_slot_ptr = false,
                    .is_pair = false,
                });
                try cap_vals.append(self.gpa, .{ .kind = .scalar, .ty = loc.ty, .val = v });
            },
            .slice_var, .dyn_var, .int128_var => {
                const pv = try self.b.readVar(loc.slot_a, self.b.current_block);
                const lv = try self.b.readVar(loc.slot_b, self.b.current_block);
                try cap_names.append(self.gpa, loc.name);
                try cap_tys.append(self.gpa, loc.ty);
                try cap_fields.append(self.gpa, .{
                    .name = loc.name,
                    .ty = loc.ty,
                    .field_offset = 0,
                    .by_slot_ptr = false,
                    .is_pair = true,
                });
                try cap_vals.append(self.gpa, .{ .kind = pairKind(self.tctx, loc.ty), .ty = loc.ty, .val = pv, .len = lv });
            },
        }
    }

    // Scalar locals use word-sized slots even for narrow Rust types.
    for (cap_tys.items, cap_vals.items) |*ty, value| {
        if (value.kind == .scalar) ty.* = typeck.TY_U64;
    }
    const closure_id: u32 = @intCast(self.out.closures.items.len);
    const cname = try self.ws.interner.intern(self.gpa, "__closure_env");
    const env_struct_ty = try self.tctx.createAnonStruct(self.gpa, cname, cap_names.items, cap_tys.items);
    const closure_ty = try self.tctx.internClosure(self.gpa, closure_id, env_struct_ty);

    const layout = self.tctx.layoutOf(env_struct_ty);
    const env_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));

    for (cap_fields.items, 0..) |*cf, idx| {
        const floc = self.tctx.lookupStructFieldByIndex(env_struct_ty, @intCast(idx)).?;
        cf.field_offset = floc.offset;
        try self.emitStoreTyped(env_slot, floc.offset, floc.ty, cap_vals.items[idx]);
    }

    try self.out.closures.append(self.gpa, .{
        .file_id = self.file_id,
        .scope = self.scope,
        .node = closure_node,
        .macro_ast = self.macro_ast,
        .self_ty = self.self_ty,
        .subst = self.subst,
        .env_struct_ty = env_struct_ty,
        .closure_ty = closure_ty,
        .captures = cap_fields,
        .use_aliases = try self.use_aliases.clone(self.gpa),
        .local_glob_enums = try self.local_glob_enums.clone(self.gpa),
    });

    return .{ .kind = .agg_ptr, .ty = closure_ty, .val = env_slot };
}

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
        .str_lit, .raw_str_lit, .byte_str_lit, .raw_byte_str_lit => {
            const bytes = try lexer.unescapeStringLit(self.gpa, text, ttag);
            defer self.gpa.free(bytes);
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

pub fn tupleConstructorType(self: *FnLowerer, name: []const u8, hint_ty: TypeId) Allocator.Error!TypeId {
    const ctor_sym = try self.ws.interner.intern(self.gpa, name);
    return if (std.mem.eql(u8, name, "Self"))
        self.self_ty
    else if (self.lookupBlockUse(ctor_sym) orelse self.res.scopedType(self.scope, ctor_sym) orelse self.res.lookupType(ctor_sym)) |type_item|
        self.constructorType(type_item, hint_ty)
    else
        typeck.TY_ERROR;
}

pub fn constructorType(self: *FnLowerer, item: ItemId, hint_ty: TypeId) TypeId {
    for ([_]TypeId{ hint_ty, self.self_ty }) |candidate| {
        if (candidate < self.tctx.types.len and self.tctx.types.items(.tag)[candidate] == .struct_ty and
            self.tctx.structs.items(.item_id)[self.tctx.types.items(.a)[candidate]] == item)
            return candidate;
    }
    return self.tctx.item_to_type.get(item) orelse typeck.TY_ERROR;
}

const ImportedVariant = struct { enum_ty: TypeId, vloc: typeck.EnumVariantLoc };

// Named variants have no ItemId in the resolver. Resolve the enum prefix
// in the declaring scope, then look up only the requested leaf in that enum.
fn variantInUses(self: *FnLowerer, scope: resolve.ScopeId, items: []const NodeIndex, sym: SymId) ?ImportedVariant {
    const a = &self.ws.files.items(.ast)[self.file_id];
    const tags = self.lexed().tokens.items(.tag);
    for (items) |node| {
        const item = if (a.nodes.items(.tag)[node] == .stmt_item) a.nodes.items(.lhs)[node] else node;
        if (item == parser.null_node or a.nodes.items(.tag)[item] != .item_use) continue;
        const start = a.nodes.items(.lhs)[item];
        const end = a.nodes.items(.rhs)[item];
        var head = start;
        while (head + 2 < end and tags[head + 1] == .colon_colon) : (head += 2) {
            const grouped = tags[head + 2] == .l_brace;
            if (!grouped and head + 3 < end and tags[head + 3] == .colon_colon) continue;
            var leaf = head + 2 + @as(u32, @intFromBool(grouped));
            while (leaf < end and tags[leaf] != .r_brace) {
                const renamed = leaf + 2 < end and tags[leaf + 1] == .kw_as;
                const binding = if (renamed) leaf + 2 else leaf;
                if (std.mem.eql(u8, self.tokSlice(binding), self.ws.interner.get(sym))) {
                    const owner = self.ws.interner.lookup(self.tokSlice(head)) orelse break;
                    const id = self.res.pathItem(self.ws, self.file_id, scope, start, head, owner, null) orelse break;
                    const ty = self.tctx.item_to_type.get(id) orelse break;
                    const name = self.ws.interner.lookup(self.tokSlice(leaf)) orelse break;
                    const loc = self.tctx.lookupEnumVariant(ty, name) orelse break;
                    return .{ .enum_ty = ty, .vloc = loc };
                }
                if (!grouped or binding + 1 >= end or tags[binding + 1] != .comma) break;
                leaf = binding + 2;
            }
            break;
        }
    }
    return null;
}

fn namedVariant(self: *FnLowerer, sym: SymId) ?ImportedVariant {
    const a = &self.ws.files.items(.ast)[self.file_id];
    var block = self.subst.block;
    while (block != parser.null_node and block < a.nodes.len and a.nodes.items(.tag)[block] == .expr_block) {
        if (variantInUses(self, self.scope, a.extra_data.items[a.nodes.items(.lhs)[block]..a.nodes.items(.rhs)[block]], sym)) |found| return found;
        block = self.res.block_parents.get(.{ .file = self.file_id, .node = block }) orelse break;
    }
    var scope = self.scope;
    while (scope != self.res.file_scopes.items[self.file_id]) {
        const module = self.res.module_items.get(scope) orelse return null;
        if (self.res.items.items(.file_id)[module] != self.file_id) return null;
        const node = self.res.items.items(.ast_node)[module];
        if (node == parser.null_node or a.nodes.items(.tag)[node] != .item_mod or a.nodes.items(.rhs)[node] == parser.null_node) return null;
        const items = a.extra_data.items[a.nodes.items(.lhs)[node]..a.nodes.items(.rhs)[node]];
        if (variantInUses(self, scope, items, sym)) |found| return found;
        const tags = self.lexed().tokens.items(.tag);
        for (items) |item| {
            if (a.nodes.items(.tag)[item] != .item_use) continue;
            const start = a.nodes.items(.lhs)[item];
            if (a.nodes.items(.rhs)[item] == start + 4 and tags[start] == .kw_super and tags[start + 1] == .colon_colon and tags[start + 2] == .star) break;
        } else return null;
        scope = self.res.scope_parent.get(scope) orelse return null;
    }
    return variantInUses(self, scope, a.rootItems(), sym);
}

fn scopedVariant(self: *FnLowerer, sym: SymId) ?ImportedVariant {
    if (namedVariant(self, sym)) |found| return found;
    const found = self.lookupScopedEnumVariant(sym) orelse return null;
    return .{ .enum_ty = found.enum_ty, .vloc = found.vloc };
}

fn targetConstant(self: *FnLowerer, name: []const u8) !?Val {
    const cfg = &self.ws.files.items(.ast)[self.file_id].cfg_env;
    const bytes = if (std.mem.eql(u8, name, "ARCH")) cfg.target_arch else if (std.mem.eql(u8, name, "OS")) cfg.target_os else return null;
    return try self.literalBytes(bytes, try self.tctx.internRef(self.gpa, typeck.TY_STR, false));
}

pub fn lowerPathExpr(self: *FnLowerer, path_node: NodeIndex, start_tok: u32, end_tok: u32, hint_ty: TypeId) !Val {
    // Macro expansion can leave a standalone $crate:: qualifier before
    // a nested macro or an empty expansion. It has no value of its own.
    const tags = self.lexed().tokens.items(.tag);
    if (start_tok > 0 and start_tok + 2 < tags.len and tags[start_tok - 1] == .dollar and
        tags[start_tok] == .kw_crate and tags[start_tok + 1] == .colon_colon and
        (tags[start_tok + 2] == .dollar or tags[start_tok + 2] == .r_brace or
            (start_tok + 3 < tags.len and tags[start_tok + 3] == .bang and end_tok <= start_tok + 2)))
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    const segs = self.collectPathSegments(start_tok, end_tok);
    if (segs.len == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };

    const last_str = self.tokSlice(segs.toks[segs.len - 1]);

    if (segs.len >= 2) {
        const family_name = self.tokSlice(segs.toks[segs.len - 2]);
        const loopback = std.mem.eql(u8, last_str, "LOCALHOST");
        if (loopback or std.mem.eql(u8, last_str, "UNSPECIFIED")) {
            if (std.mem.eql(u8, family_name, "Ipv4Addr")) {
                const sym = try self.ws.interner.intern(self.gpa, "$net::Ipv4Addr");
                const ip_ty = blk: {
                    for (self.tctx.types.items(.tag), 0..) |tag, i| {
                        if (tag == .struct_ty and self.tctx.structNameSym(@intCast(i)) == sym) break :blk @as(TypeId, @intCast(i));
                    }
                    break :blk try self.tctx.createAnonStruct(self.gpa, sym, &.{try self.ws.interner.intern(self.gpa, "ip")}, &.{typeck.TY_U32});
                };
                const ip_slot = try self.emitEntryAlloca(4, 4);
                try self.b.store32(ip_slot, try self.b.constU64(if (loopback) 0x0100007f else 0), 0);
                return .{ .kind = .agg_ptr, .ty = ip_ty, .val = ip_slot };
            }
            if (std.mem.eql(u8, family_name, "Ipv6Addr")) {
                const ip_ty = try self.tctx.internIpv6Addr(self.gpa, self.ws);
                const ip_slot = try self.zeroedSlot(ip_ty);
                if (loopback) try self.b.store8(ip_slot, try self.b.constU64(1), 15);
                return .{ .kind = .agg_ptr, .ty = ip_ty, .val = ip_slot };
            }
        }
    }

    const imported_consts = if (self.importedOwner(segs)) |alias|
        std.mem.eql(u8, self.ws.interner.get(alias.namespace), "env") and std.mem.eql(u8, self.ws.interner.get(alias.name), "consts")
    else
        false;
    if (imported_consts or (segs.len == 4 and std.mem.eql(u8, self.tokSlice(segs.toks[0]), "std") and
        std.mem.eql(u8, self.tokSlice(segs.toks[1]), "env") and std.mem.eql(u8, self.tokSlice(segs.toks[2]), "consts")))
    {
        if (try targetConstant(self, last_str)) |value| return value;
    }

    if (self.stdPathMember(segs)) |member| switch (member) {
        .MAIN_SEPARATOR => return .{ .kind = .scalar, .ty = typeck.TY_CHAR, .val = try self.b.constU64('/') },
        .MAIN_SEPARATOR_STR => return self.literalBytes("/", try self.tctx.internRef(self.gpa, typeck.TY_STR, false)),
        .is_separator => return .{
            .kind = .scalar,
            .ty = try self.tctx.internFnPtr(self.gpa, typeck.TY_BOOL, &.{typeck.TY_CHAR}),
            .val = try self.b.fnPtr(try self.helper(.path_separator)),
        },
        .absolute => return error.UnsupportedConstruct,
    };

    if (segs.len >= 2) {
        const imported_owner = self.importedOwner(segs);
        const owner_name = if (imported_owner) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
        if (std.mem.eql(u8, owner_name, "Bound") and std.mem.eql(u8, last_str, "Unbounded") and try self.scopedOwner(segs) == null) {
            const hint = try self.variantHint(segs, end_tok, hint_ty, .enum_ty, null);
            return self.emitBound(self.tctx.boundElem(hint) orelse typeck.TY_ERROR, .Unbounded, null);
        }
        if (std.mem.eql(u8, owner_name, "FpCategory") and try self.scopedOwner(segs) == null) {
            if (std.meta.stringToEnum(FpCategory, last_str)) |category|
                return .{ .kind = .scalar, .ty = typeck.TY_FP_CATEGORY, .val = try self.b.constU64(@backingInt(category)) };
        }
        if (std.mem.eql(u8, owner_name, "Ordering") and try self.scopedOwner(segs) == null) {
            const module = if (imported_owner) |alias| self.ws.interner.get(alias.namespace) else if (segs.len >= 3) self.tokSlice(segs.toks[segs.len - 3]) else "";
            if (!std.mem.eql(u8, module, "cmp")) {
                if (std.meta.stringToEnum(AtomicOrdering, last_str)) |order|
                    return .{ .kind = .scalar, .ty = typeck.TY_ATOMIC_ORDERING, .val = try self.b.constU64(@backingInt(order)) };
            }
            if (std.mem.eql(u8, module, "atomic")) return error.UnsupportedConstruct;
            if (orderingCode(last_str)) |code|
                return .{ .kind = .scalar, .ty = typeck.TY_ORDERING, .val = try self.b.constU64(code) };
        }
        if (std.mem.eql(u8, last_str, "ZERO") and std.mem.eql(u8, owner_name, "Duration") and try self.scopedOwner(segs) == null)
            return .{ .kind = .scalar, .ty = typeck.TY_DURATION, .val = try self.b.constU64(0) };
        if (std.mem.eql(u8, owner_name, "ErrorKind") and try self.scopedOwner(segs) == null) {
            const kinds = std.StaticStringMap(u64).initComptime(.{
                .{ "NotFound", 2 }, // ENOENT
                .{ "Interrupted", interrupted_code }, // EINTR
                .{ "Deadlock", 11 }, // EDEADLK
                .{ "OutOfMemory", 12 }, // ENOMEM
                .{ "PermissionDenied", 13 }, // EACCES
                .{ "AlreadyExists", 17 }, // EEXIST
                .{ "CrossesDevices", 18 }, // EXDEV
                .{ "NotADirectory", 20 }, // ENOTDIR
                .{ "IsADirectory", 21 }, // EISDIR
                .{ "InvalidInput", 22 }, // EINVAL
                .{ "BrokenPipe", 32 }, // EPIPE
                .{ "WouldBlock", 35 }, // EAGAIN
                .{ "Unsupported", 45 }, // ENOTSUP
                .{ "AddrInUse", 48 }, // EADDRINUSE
                .{ "AddrNotAvailable", 49 }, // EADDRNOTAVAIL
                .{ "ConnectionAborted", 53 }, // ECONNABORTED
                .{ "ConnectionReset", 54 }, // ECONNRESET
                .{ "NotConnected", 57 }, // ENOTCONN
                .{ "TimedOut", 60 }, // ETIMEDOUT
                .{ "ConnectionRefused", 61 }, // ECONNREFUSED
                .{ "DirectoryNotEmpty", 66 }, // ENOTEMPTY
                .{ "WriteZero", write_zero_code },
                .{ "Other", other_code },
                .{ "InvalidData", invalid_data_code },
                .{ "UnexpectedEof", invalid_data_code - 1 },
            });
            if (kinds.get(last_str)) |value| return .{ .kind = .scalar, .ty = typeck.TY_I64, .val = try self.b.constU64(value) };
        }
        if (primitiveFromName(self.tokSlice(segs.toks[segs.len - 2]))) |ty| {
            inline for (.{ f32, f64 }, .{ typeck.TY_F32, typeck.TY_F64 }) |F, float_ty| {
                if (ty == float_ty) {
                    const value: ?F = if (std.mem.eql(u8, last_str, "NAN"))
                        std.math.nan(F)
                    else if (std.mem.eql(u8, last_str, "MAX"))
                        std.math.floatMax(F)
                    else if (std.mem.eql(u8, last_str, "MIN"))
                        -std.math.floatMax(F)
                    else if (std.mem.eql(u8, last_str, "INFINITY"))
                        std.math.inf(F)
                    else if (std.mem.eql(u8, last_str, "NEG_INFINITY"))
                        -std.math.inf(F)
                    else if (std.mem.eql(u8, last_str, "EPSILON"))
                        std.math.floatEps(F)
                    else if (std.mem.eql(u8, last_str, "MIN_POSITIVE"))
                        std.math.floatMin(F)
                    else
                        null;
                    if (value) |v| return .{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(@bitCast(@as(f64, v))) };
                }
            }
            if (self.tctx.isInt128(ty)) {
                const signed = ty == typeck.TY_I128;
                if (std.mem.eql(u8, last_str, "MIN")) return self.const128(ty, if (signed) 1 << 127 else 0);
                if (std.mem.eql(u8, last_str, "MAX")) return self.const128(ty, if (signed) (1 << 127) - 1 else std.math.maxInt(u128));
            }
        }
        if (segs.len >= 3 and std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "consts")) {
            if (primitiveFromName(self.tokSlice(segs.toks[segs.len - 3]))) |ty| {
                if (ty == typeck.TY_F32 or ty == typeck.TY_F64) {
                    const cval: ?f64 = if (std.mem.eql(u8, last_str, "LN_2"))
                        std.math.ln2
                    else if (std.mem.eql(u8, last_str, "LN_10"))
                        std.math.ln10
                    else if (std.mem.eql(u8, last_str, "PI"))
                        std.math.pi
                    else if (std.mem.eql(u8, last_str, "TAU"))
                        std.math.tau
                    else if (std.mem.eql(u8, last_str, "E"))
                        std.math.e
                    else if (std.mem.eql(u8, last_str, "SQRT_2"))
                        std.math.sqrt2
                    else if (std.mem.eql(u8, last_str, "LOG2_E"))
                        std.math.log2e
                    else if (std.mem.eql(u8, last_str, "LOG10_E"))
                        std.math.log10e
                    else
                        null;
                    if (cval) |v| {
                        const out_v: f64 = if (ty == typeck.TY_F32) @as(f64, @as(f32, @floatCast(v))) else v;
                        return .{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(@bitCast(out_v)) };
                    }
                }
            }
        }
    }

    // Single-segment local variable, const generic param, scoped const, glob enum variant, or Option::None.

    if (segs.len == 1) {
        const sym = try self.ws.interner.intern(self.gpa, last_str);
        if (self.lookupLocal(sym)) |loc| {
            return self.readLocal(loc);
        }
        if (self.subst.lookupConst(sym)) |cval| {
            return .{ .kind = .scalar, .ty = if (self.tctx.isInt(hint_ty)) hint_ty else typeck.TY_USIZE, .val = try self.b.constU64(cval) };
        }
        if (self.lookupScopedConst(sym)) |c_item| {
            return self.lowerConstItem(c_item);
        }
        if (scopedVariant(self, sym)) |found| {
            return self.emitEnumVariant(found.enum_ty, found.vloc, &.{});
        }
        if (self.localSubst().lookupBlockBuiltin(sym) orelse self.res.lookupBuiltinAlias(self.scope, sym)) |alias| {
            const ns_name = self.ws.interner.get(alias.namespace);
            const item_name = self.ws.interner.get(alias.name);
            if (std.mem.eql(u8, ns_name, "consts")) {
                if (try targetConstant(self, item_name)) |value| return value;
            } else if (std.mem.eql(u8, ns_name, "Ordering")) {
                if (std.meta.stringToEnum(AtomicOrdering, item_name)) |order|
                    return .{ .kind = .scalar, .ty = typeck.TY_ATOMIC_ORDERING, .val = try self.b.constU64(@backingInt(order)) };
                if (orderingCode(item_name)) |code|
                    return .{ .kind = .scalar, .ty = typeck.TY_ORDERING, .val = try self.b.constU64(code) };
            } else if (std.mem.eql(u8, ns_name, "FpCategory")) {
                if (std.meta.stringToEnum(FpCategory, item_name)) |category|
                    return .{ .kind = .scalar, .ty = typeck.TY_FP_CATEGORY, .val = try self.b.constU64(@backingInt(category)) };
            }
        }
    }

    // A module-qualified value belongs to that module, even when a type
    // elsewhere has the same name and defines an associated constant.
    const qualifier_scope = if (segs.len >= 2) try self.moduleScope(segs.toks[0 .. segs.len - 1]) else null;
    if (qualifier_scope) |scope| {
        const sym = try self.ws.interner.intern(self.gpa, last_str);
        if (self.res.lookupInScope(scope, sym)) |item| {
            const kind = self.res.items.items(.kind)[item];
            if (kind == .const_def or kind == .static_def) return self.lowerConstItem(item);
        }
    }

    // Qualified associated constants & unit enum variants: `u64::MAX`, `Self::MAX`, `Hasher::PRIME`, `Option::None`, `LineTerminatorImp::CRLF`.
    if (segs.len >= 2) {
        const prev_str = self.tokSlice(segs.toks[segs.len - 2]);
        if (std.mem.eql(u8, prev_str, "Option") and std.mem.eql(u8, last_str, "None")) {
            return self.emitOptionNone(try self.variantHint(segs, end_tok, hint_ty, .option_ty, null));
        }
        const prim_ty_opt: ?TypeId = blk: {
            if (std.mem.eql(u8, prev_str, "Self") and (self.tctx.isInt(self.self_ty) or self.tctx.isFloat(self.self_ty)))
                break :blk self.self_ty;
            if (primitiveFromName(prev_str)) |p| break :blk p;
            const psym = try self.ws.interner.intern(self.gpa, prev_str);
            if (self.subst.lookup(psym)) |st| {
                if (self.tctx.isInt(st) or self.tctx.isFloat(st)) break :blk st;
            }
            break :blk null;
        };
        if (prim_ty_opt) |pty| {
            if (self.tctx.isInt(pty) and std.mem.eql(u8, last_str, "BITS")) {
                return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(self.tctx.layoutOf(pty).size * 8) };
            }
            if (self.tctx.isFloat(pty)) {
                const is_f64 = pty == typeck.TY_F64;
                if (std.mem.eql(u8, last_str, "MANTISSA_DIGITS")) return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(if (is_f64) 53 else 24) };
                if (std.mem.eql(u8, last_str, "DIGITS")) return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(if (is_f64) 15 else 6) };
                if (std.mem.eql(u8, last_str, "RADIX")) return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(2) };
                if (std.mem.eql(u8, last_str, "MIN_EXP")) return .{ .kind = .scalar, .ty = typeck.TY_I32, .val = try self.b.constU64(@bitCast(@as(i64, if (is_f64) -1021 else -125))) };
                if (std.mem.eql(u8, last_str, "MAX_EXP")) return .{ .kind = .scalar, .ty = typeck.TY_I32, .val = try self.b.constU64(if (is_f64) 1024 else 128) };
                if (std.mem.eql(u8, last_str, "MIN_10_EXP")) return .{ .kind = .scalar, .ty = typeck.TY_I32, .val = try self.b.constU64(@bitCast(@as(i64, if (is_f64) -307 else -37))) };
                if (std.mem.eql(u8, last_str, "MAX_10_EXP")) return .{ .kind = .scalar, .ty = typeck.TY_I32, .val = try self.b.constU64(if (is_f64) 308 else 38) };
                if (std.mem.eql(u8, last_str, "BITS")) return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(if (is_f64) 64 else 32) };
            }
            if (std.mem.eql(u8, last_str, "MAX")) {
                if (self.tctx.isInt128(pty)) {
                    const signed = pty == typeck.TY_I128;
                    return self.const128(pty, if (signed) (1 << 127) - 1 else std.math.maxInt(u128));
                }
                const max_v: u64 = switch (pty) {
                    typeck.TY_U8 => std.math.maxInt(u8),
                    typeck.TY_U16 => std.math.maxInt(u16),
                    typeck.TY_U32 => std.math.maxInt(u32),
                    typeck.TY_U64, typeck.TY_USIZE => std.math.maxInt(u64),
                    typeck.TY_I8 => @intCast(std.math.maxInt(i8)),
                    typeck.TY_I16 => @intCast(std.math.maxInt(i16)),
                    typeck.TY_I32 => @intCast(std.math.maxInt(i32)),
                    typeck.TY_I64, typeck.TY_ISIZE => @intCast(std.math.maxInt(i64)),
                    else => std.math.maxInt(u64),
                };
                return .{ .kind = .scalar, .ty = pty, .val = try self.b.constU64(max_v) };
            }
            if (std.mem.eql(u8, last_str, "MIN")) {
                if (self.tctx.isInt128(pty)) {
                    const signed = pty == typeck.TY_I128;
                    return self.const128(pty, if (signed) 1 << 127 else 0);
                }
                const min_v: u64 = switch (pty) {
                    typeck.TY_I8 => @bitCast(@as(i64, std.math.minInt(i8))),
                    typeck.TY_I16 => @bitCast(@as(i64, std.math.minInt(i16))),
                    typeck.TY_I32 => @bitCast(@as(i64, std.math.minInt(i32))),
                    typeck.TY_I64, typeck.TY_ISIZE => @bitCast(@as(i64, std.math.minInt(i64))),
                    else => 0,
                };
                return .{ .kind = .scalar, .ty = pty, .val = try self.b.constU64(min_v) };
            }
        }

        // Associated const `Owner::CONST` or `Self::CONST` (e.g. `Hasher::OFFSET_BASIS`, `Hasher::PRIME`)!
        const owner_sym: SymId = if (std.mem.eql(u8, prev_str, "Self"))
            self.tctx.structNameSym(self.self_ty) orelse .empty
        else
            try self.ws.interner.intern(self.gpa, prev_str);
        const const_sym = try self.ws.interner.intern(self.gpa, last_str);
        if (try self.lowerAssociatedConst(segs, owner_sym, const_sym)) |value| return value;

        if (segs.len == 2 and std.mem.eql(u8, prev_str, "Self")) {
            if (self.tctx.lookupEnumVariant(self.self_ty, const_sym)) |variant|
                return self.emitEnumVariant(self.self_ty, variant, &.{});
        }

        // Unit enum variant `EnumName::Variant` (e.g. `LineTerminatorImp::CRLF`)!
        if (try self.scopedOwner(segs) orelse (if (segs.len == 2 and !self.explicitStdOwner(segs)) self.res.lookupType(owner_sym) else null)) |type_item| {
            if (self.tctx.item_to_type.get(type_item)) |ety| {
                if (ety < self.tctx.types.len and self.tctx.types.items(.tag)[ety] == .enum_ty) {
                    if (self.tctx.lookupEnumVariant(ety, const_sym)) |vloc| {
                        return self.emitEnumVariant(ety, vloc, &.{});
                    }
                }
            }
        }
    }

    // Resolve the value constructor in the declaration scope. Empty tuple
    // and braced structs have the same layout but no bare value.
    const unit_item: ?ItemId = blk: {
        if (segs.len == 1 and std.mem.eql(u8, last_str, "Self")) {
            if (self.self_ty >= self.tctx.types.len or self.tctx.types.items(.tag)[self.self_ty] != .struct_ty) break :blk null;
            break :blk self.tctx.structs.items(.item_id)[self.tctx.types.items(.a)[self.self_ty]];
        }
        const sym = try self.ws.interner.intern(self.gpa, last_str);
        if (segs.len == 1) break :blk self.lookupBlockUse(sym) orelse self.res.scopedType(self.scope, sym);
        const scope = qualifier_scope orelse break :blk null;
        break :blk self.res.scopedType(scope, sym);
    };
    if (unit_item) |item| {
        if (self.isUnitStruct(item)) {
            const sty = self.constructorType(item, hint_ty);
            if (sty == typeck.TY_ERROR) return error.UnsupportedConstruct;
            const layout = self.tctx.layoutOf(sty);
            return .{ .kind = .agg_ptr, .ty = sty, .val = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align") };
        }
    }

    if (std.mem.eql(u8, last_str, "PhantomData") and
        (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "marker")))
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    if (segs.len == 1 and std.mem.eql(u8, last_str, "None")) return self.emitOptionNone(try self.variantHint(segs, end_tok, hint_ty, .option_ty, null));
    var fn_item = try self.resolveFreeFnItem(segs);
    var owner_ty: TypeId = typeck.TY_ERROR;
    if (fn_item == null) {
        if (try self.associatedPathMethod(segs)) |method| {
            fn_item = method.item;
            owner_ty = method.ty;
        }
    }
    if (fn_item) |item| {
        const fi = self.res.items.items(.file_id)[item];
        const node = self.res.items.items(.ast_node)[item];
        const gparams = try typeck.extractFnGenericParams(self.gpa, self.ws, fi, node);
        var type_args: [4]TypeId = @splat(typeck.TY_ERROR);
        var const_args: [4]u64 = @splat(0);
        if (gparams.len != 0) {
            var has_const_arg: [4]bool = @splat(false);
            try self.parseFnArgs(gparams, self.pathTurbofish(segs, end_tok), &type_args, &const_args, &has_const_arg);
            var nt: usize = 0;
            var nc: usize = 0;
            for (0..gparams.len) |i| {
                if (gparams.is_const[i]) {
                    if (nc >= const_args.len or !has_const_arg[nc]) return error.UnsupportedConstruct;
                    nc += 1;
                } else {
                    if (nt >= type_args.len) return error.UnsupportedConstruct;
                    nt += 1;
                }
            }
            const tc = self.tctx;
            if (std.mem.indexOfScalar(TypeId, type_args[0..nt], typeck.TY_ERROR) != null and
                hint_ty < tc.types.len and tc.types.items(.tag)[hint_ty] == .fn_ptr)
            {
                const sig = tc.fn_sigs.get(item) orelse return error.UnsupportedConstruct;
                const params = tc.fnSigParams(sig);
                if (params.len != tc.types.items(.b)[hint_ty]) return error.UnsupportedConstruct;
                const start = tc.types.items(.a)[hint_ty];
                const expected = tc.extra_types.items[start..];
                for (params, 0..) |param, i|
                    inferCallType(tc, gparams, &type_args, param.ty, expected[i + 1], false);
                inferCallType(tc, gparams, &type_args, sig.ret_ty, expected[0], false);
            }
            for (type_args[0..nt]) |arg| {
                if (arg == typeck.TY_ERROR or tc.types.items(.tag)[arg] == .generic_param or
                    tc.types.items(.tag)[arg] == .type_var) return error.UnsupportedConstruct;
            }
        }
        const id = try ensureMonoFnWithConsts(self.gpa, self.ws, self.res, self.tctx, self.out, item, owner_ty, type_args, const_args);
        const spec = self.out.fn_specs.items[id];
        const params = spec.params[0..spec.param_len];
        var small: [64]TypeId = undefined;
        const inputs = if (params.len <= small.len) small[0..params.len] else try self.gpa.alloc(TypeId, params.len);
        defer if (params.len > small.len) self.gpa.free(inputs);
        for (params, inputs) |param, *input| input.* = param.ty;
        const ty = try self.tctx.internFnPtr(self.gpa, spec.ret_ty, inputs);
        return .{ .kind = .scalar, .ty = ty, .val = try self.b.fnPtr(id) };
    }
    const starts = self.lexed().tokens.items(.start);
    const full = if (segs.len > 1 and end_tok <= starts.len) self.src()[starts[start_tok] .. starts[end_tok - 1] + self.tokSlice(end_tok - 1).len] else last_str;
    self.noteError(if (segs.len > 1) "UnresolvedPath" else "UnknownVariable", full, path_node, "unresolved path");
    if (!self.opts.json_errors and self.opts.collect_errors <= 1) std.debug.print("  -> unresolved path ending in {s} at token {d}\n", .{ last_str, start_tok });
    return error.UnknownVariable;
}

pub fn zeroedSlot(self: *FnLowerer, ty: TypeId) !ValueId {
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(@max(1, layout.size), layout.@"align");
    const zero = try self.b.constU64(0);
    var off: u32 = 0;
    while (layout.size - off >= 8) : (off += 8) try self.b.store64(slot, zero, off);
    while (off < layout.size) : (off += 1) try self.b.store8(slot, zero, off);
    return slot;
}

pub const BoundTag = enum(u64) { Included, Excluded, Unbounded };

// Tuple bounds carry runtime discriminants. Skip absent payloads before
// loading them, since the element may itself contain references.
pub fn tupleBound(self: *FnLowerer, ptr: ValueId, field: typeck.FieldLoc, elem: TypeId, item: ?Val, start: bool) anyerror!Val {
    const b = &self.b;
    const tag = try b.load64(ptr, field.offset);
    const offset = field.offset + std.mem.alignForward(u32, 8, @max(1, self.tctx.layoutOf(elem).@"align"));
    const probe = item orelse {
        const ref = try self.tctx.internRef(self.gpa, elem, false);
        const ty = try self.tctx.internBound(self.gpa, self.ws, ref);
        const slot = try self.emitEnumSlot(ty, 0);
        try b.store64(slot, tag, 0);
        try b.store64(slot, try b.gep(ptr, try b.constU64(offset), 1), 8);
        return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
    };
    const unbounded = try b.cmp(.cmp_eq, tag, try b.constU64(@backingInt(BoundTag.Unbounded)));
    const result = self.allocVarId();
    const bounded = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(result, b.current_block, unbounded);
    try b.branch(unbounded, done, bounded);
    b.switchToBlock(bounded);
    try b.sealBlock(bounded);
    const value = try self.emitLoadTyped(ptr, offset, elem);
    const order = if (start) try self.compareKeys(value, probe) else try self.compareKeys(probe, value);
    const included = try b.cmp(.cmp_eq, tag, try b.constU64(@backingInt(BoundTag.Included)));
    try b.writeVar(result, b.current_block, try b.bitOr(order.less, try b.bitAnd(included, order.equal)));
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.readVar(result, done) };
}

pub fn emitBound(self: *FnLowerer, elem: TypeId, tag: BoundTag, payload: ?Val) !Val {
    const ty = try self.tctx.internBound(self.gpa, self.ws, elem);
    const name = try self.ws.interner.intern(self.gpa, @tagName(tag));
    const loc = self.tctx.lookupEnumVariant(ty, name) orelse return error.UnsupportedConstruct;
    return self.emitEnumVariant(ty, loc, if (payload) |v| &.{v} else &.{});
}

pub fn emitEnumSlot(self: *FnLowerer, enum_ty: TypeId, discr: u64) !ValueId {
    const slot = try self.zeroedSlot(enum_ty);
    try self.b.store64(slot, try self.b.constU64(discr), 0);
    return slot;
}

pub fn emitEnumVariant(self: *FnLowerer, enum_ty: TypeId, vloc: typeck.EnumVariantLoc, arg_vals: []const Val) !Val {
    if (!self.tctx.enumHasPayload(enum_ty)) {
        return .{ .kind = .scalar, .ty = enum_ty, .val = try self.b.constU64(vloc.discr) };
    }
    const slot = try self.emitEnumSlot(enum_ty, vloc.discr);
    var off: u32 = 8;
    for (arg_vals, 0..) |av, idx| {
        const pt = if (idx < vloc.payload_tys.len) vloc.payload_tys[idx] else av.ty;
        const pl = self.tctx.layoutOf(pt);
        const al = @max(pl.@"align", 1);
        off = (off +| (al - 1)) & ~(al - 1);
        try self.emitStoreTyped(slot, off, pt, av);
        off +|= pl.size;
    }
    return .{ .kind = .agg_ptr, .ty = enum_ty, .val = slot };
}

pub fn lowerItemAccess(self: *FnLowerer, item_id: ItemId, address: bool, receiver: TypeId) anyerror!Val {
    var cursor = self.active_const;
    while (cursor) |active| : (cursor = active.previous) {
        if (active.item == item_id) return error.ConstCycle;
    }
    const frame = ConstFrame{ .item = item_id, .previous = self.active_const };
    self.active_const = &frame;
    defer self.active_const = frame.previous;

    const fi = self.res.items.items(.file_id)[item_id];
    const node = self.res.items.items(.ast_node)[item_id];
    const ast_c = &self.ws.files.items(.ast)[fi];
    const ty_node = ast_c.nodes.items(.lhs)[node];
    const init_expr = ast_c.nodes.items(.rhs)[node];
    if (init_expr != parser.null_node) {
        const saved_fi = self.file_id;
        const saved_scope = self.scope;
        const saved_macro = self.macro_ast;
        const saved_self = self.self_ty;
        const saved_subst = self.subst;
        // Associated initializers resolve both type-position and expression-position
        // Self in the declaring impl, including nested references to other constants.
        const owner = self.res.items.items(.owner_type)[item_id];
        if (owner == .empty) {
            // Free items cannot capture Self or the caller's generic parameters.
            self.self_ty = typeck.TY_ERROR;
            self.subst = .{};
        } else if (receiver != typeck.TY_ERROR) {
            self.self_ty = receiver;
            self.subst = typeck.associatedConstSubst(self.res, self.tctx, item_id, receiver);
        } else if ((self.tctx.structNameSym(self.self_ty) orelse .empty) != owner) {
            const owner_item = self.res.lookupType(owner) orelse return error.UnsupportedConstruct;
            self.self_ty = self.tctx.item_to_type.get(owner_item) orelse return error.UnsupportedConstruct;
            self.subst = .{ .self_ty = self.self_ty, .self_owner_sym = owner };
        }
        // A caller's local bindings cannot shadow names in a const initializer.
        const saved_locals = self.locals;
        self.locals = .empty;
        const saved_uses = self.use_aliases;
        self.use_aliases = .empty;
        const saved_globs = self.local_glob_enums;
        self.local_glob_enums = .empty;
        self.file_id = fi;
        self.scope = self.res.items.items(.scope)[item_id];
        self.subst.setItemScope(self.res, item_id);
        self.macro_ast = null;
        defer {
            self.locals.deinit(self.gpa);
            self.locals = saved_locals;
            self.use_aliases.deinit(self.gpa);
            self.use_aliases = saved_uses;
            self.local_glob_enums.deinit(self.gpa);
            self.local_glob_enums = saved_globs;
            self.self_ty = saved_self;
            self.subst = saved_subst;
            self.file_id = saved_fi;
            self.scope = saved_scope;
            self.macro_ast = saved_macro;
        }
        if (self.res.declaring_block.get(item_id)) |block| try self.bindEnclosingItems(block);
        const decl_ty: TypeId = if (ty_node != parser.null_node)
            try resolveLowerType(self.gpa, self.ws, self.res, self.tctx, fi, ty_node, &self.localSubst())
        else
            typeck.TY_ERROR;
        const atomic = decl_ty < self.tctx.types.len and self.tctx.types.items(.tag)[decl_ty] == .atomic_ty;
        const lazy = decl_ty < self.tctx.types.len and self.tctx.types.items(.tag)[decl_ty] == .lazy_lock_ty;
        if (ast_c.nodes.items(.tag)[node] == .item_static) {
            if (decl_ty == typeck.TY_ERROR or decl_ty >= self.tctx.types.len) return error.UnsupportedConstruct;
            var local_key = false;
            const specialized = atomic or lazy or self.tctx.types.items(.tag)[decl_ty] == .once_lock_ty;
            const inner = self.tctx.types.items(.a)[decl_ty];
            if (specialized) {
                if (ast_c.nodes.items(.tag)[init_expr] != .expr_call or ast_c.callArgs(init_expr).len != @intFromBool(atomic or lazy)) return error.UnsupportedConstruct;
                const path = ast_c.nodes.items(.lhs)[init_expr];
                if (ast_c.nodes.items(.tag)[path] != .expr_path) return error.UnsupportedConstruct;
                const segs = self.collectPathSegments(ast_c.nodes.items(.lhs)[path], ast_c.nodes.items(.rhs)[path]);
                if (segs.len < 2) return error.UnsupportedConstruct;
                const ctor_owner = if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
                local_key = lazy and std.mem.eql(u8, ctor_owner, "LocalKey");
                const valid_owner = if (lazy)
                    local_key or std.mem.eql(u8, ctor_owner, "LazyLock")
                else if (atomic)
                    if (try self.scopedOwner(segs) != null)
                        try self.resolveTypeSpan(segs.start, segs.toks[segs.len - 1] - 1) == decl_ty
                    else
                        typeck.atomicScalarType(ctor_owner) == inner or
                            (self.tctx.types.items(.tag)[inner] == .ptr_mut and std.mem.eql(u8, ctor_owner, "AtomicPtr"))
                else
                    typeck.isOnceType(ctor_owner);
                if (!valid_owner or
                    !std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 1]), "new")) return error.UnsupportedConstruct;
            }
            const initial_node = if (atomic) ast_c.callArgs(init_expr)[0] else init_expr;
            const initialize = !specialized or (atomic and (ast_c.nodes.items(.tag)[initial_node] != .expr_literal or
                !std.mem.eql(u8, self.tokSlice(ast_c.nodes.items(.main_tok)[initial_node]), "0")));
            const layout = self.tctx.layoutOf(decl_ty);
            if (layout.size > LoweredModule.static_capacity) return error.UnsupportedConstruct;
            // The guard follows the entire value, including fat-pointer metadata.
            const payload = std.mem.alignForward(u32, @max(layout.size, 1), 8);
            const slot = self.out.static_offsets.get(item_id) orelse blk: {
                const start = std.mem.alignForward(u32, self.out.static_end, @max(layout.@"align", 8));
                const size: u32 = if (initialize) payload + 8 else payload;
                if (start > LoweredModule.static_capacity or size > LoweredModule.static_capacity - start) return error.UnsupportedConstruct;
                const fresh = LoweredModule.StaticSlot{ .offset = start };
                try self.out.static_offsets.put(self.gpa, item_id, fresh);
                self.out.static_end = start + size;
                break :blk fresh;
            };
            const os = self.ws.files.items(.ast)[self.file_id].cfg_env.target_os;
            const storage = if (local_key and (std.mem.eql(u8, os, "macos") or std.mem.eql(u8, os, "linux"))) try localArena(self) else blk: {
                const base = try self.b.globalAddr(24);
                const zero = try self.b.constU64(0);
                const busy = try self.b.constU64(1);
                const retry = try self.b.createBlock();
                const check = try self.b.createBlock();
                const allocate = try self.b.createBlock();
                const done = try self.b.createBlock();
                try self.b.branch(try self.b.cmp(.cmp_ult, busy, try self.b.atomicLoad(.u64, base)), done, retry);
                self.b.switchToBlock(retry);
                const prior = try self.b.atomicCas(.u64, base, zero, busy);
                try self.b.branch(try self.b.cmp(.cmp_eq, prior, zero), allocate, check);
                self.b.switchToBlock(check);
                try self.b.sealBlock(check);
                try self.b.branch(try self.b.cmp(.cmp_eq, prior, busy), retry, done);
                try self.b.sealBlock(retry);
                self.b.switchToBlock(allocate);
                try self.b.sealBlock(allocate);
                const arena = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(LoweredModule.static_capacity)});
                try self.b.atomicStore(.u64, base, arena);
                try self.b.jump(done);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
                break :blk try self.b.atomicLoad(.u64, base);
            };
            const ptr = try self.b.gep(storage, try self.b.constU64(slot.offset), 1);
            if (lazy) {
                // Static closures cannot capture locals. Reuse their identity across
                // access sites, including a recursive reference from the initializer.
                const callable = if (slot.initializer) |ty|
                    Val{ .kind = .agg_ptr, .ty = ty, .val = try self.emitEntryAlloca(8, 8) }
                else
                    try self.lowerExpr(ast_c.callArgs(init_expr)[0]);
                if (ast_c.nodes.items(.tag)[ast_c.callArgs(init_expr)[0]] == .expr_closure) {
                    const cached = self.out.static_offsets.getPtr(item_id) orelse return error.UnsupportedConstruct;
                    cached.initializer = callable.ty;
                }
                var value = try self.initOnce(.{ .kind = .agg_ptr, .ty = decl_ty, .val = ptr }, callable, false);
                value.lazy_payload_ref = true;
                return value;
            }
            if (initialize) {
                const guard = try self.b.gep(ptr, try self.b.constU64(payload), 1);
                const zero = try self.b.constU64(0);
                const one = try self.b.constU64(1);
                const busy = try self.b.constU64(2);
                const retry = try self.b.createBlock();
                const check = try self.b.createBlock();
                const write = try self.b.createBlock();
                const ready = try self.b.createBlock();
                try self.b.branch(try self.b.cmp(.cmp_eq, try self.b.atomicLoad(.u64, guard), one), ready, retry);
                self.b.switchToBlock(retry);
                const prior = try self.b.atomicCas(.u64, guard, zero, busy);
                try self.b.branch(try self.b.cmp(.cmp_eq, prior, zero), write, check);
                self.b.switchToBlock(check);
                try self.b.sealBlock(check);
                try self.b.branch(try self.b.cmp(.cmp_eq, prior, one), ready, retry);
                try self.b.sealBlock(retry);
                self.b.switchToBlock(write);
                try self.b.sealBlock(write);
                const initial_ty = if (atomic) inner else decl_ty;
                const initial = try self.lowerExprWithHint(initial_node, initial_ty);
                try self.emitStoreTyped(ptr, 0, initial_ty, initial);
                try self.b.atomicStore(.u64, guard, one);
                try self.b.jump(ready);
                self.b.switchToBlock(ready);
                try self.b.sealBlock(ready);
            }
            if (!address and !specialized) return self.emitLoadTyped(ptr, 0, decl_ty);
            return .{ .kind = .agg_ptr, .ty = decl_ty, .val = ptr };
        }
        return self.coercePair(try self.lowerExprWithHint(init_expr, decl_ty), decl_ty);
    }
    return error.MissingConstInitializer;
}

pub fn emitOptionNone(self: *FnLowerer, hint_ty: TypeId) !Val {
    const opt_ty = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
        hint_ty
    else
        try self.tctx.internOption(self.gpa, typeck.TY_USIZE);
    const layout = self.tctx.layoutOf(opt_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const z = try self.b.constU64(0);
    try self.b.store64(slot, z, 0); // tag = 0 (None)
    if (layout.size >= 16) try self.b.store64(slot, z, 8);
    if (isPairType(self.tctx, self.tctx.types.items(.a)[opt_ty])) try self.b.store64(slot, z, 16);
    return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
}

pub fn emitOptionSome(self: *FnLowerer, inner_val: Val, hint_ty: TypeId) !Val {
    const inner_ty = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
        self.tctx.types.items(.a)[hint_ty]
    else
        inner_val.ty;
    const payload_ty = if (typeHasUnknown(self.tctx, inner_ty)) try self.unifyTypes(inner_ty, inner_val.ty) else inner_ty;
    return self.emitTaggedOption(inner_val, payload_ty, try self.b.constU64(1));
}

fn storeTaggedPayload(self: *FnLowerer, slot: ValueId, size: u64, ty: TypeId, value: Val) !void {
    // Aggregate copies can read the entire word even for narrow literals.
    if (size >= 16 and value.kind == .scalar and self.tctx.layoutOf(ty).size < 8)
        try self.b.store64(slot, try self.b.constU64(0), 8);
    try self.emitStoreTyped(slot, 8, ty, value);
}

pub fn emitTaggedOption(self: *FnLowerer, inner_val: Val, inner_ty: TypeId, present: ValueId) !Val {
    const opt_ty = try self.tctx.internOption(self.gpa, inner_ty);
    const layout = self.tctx.layoutOf(opt_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    try self.b.store64(slot, present, 0);
    try storeTaggedPayload(self, slot, layout.size, inner_ty, inner_val);
    return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
}

pub fn emitResultOk(self: *FnLowerer, ok_val: Val, hint_ty: TypeId) !Val {
    var ok_ty = ok_val.ty;
    var err_ty: TypeId = typeck.TY_VOID;
    if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty) {
        const h_ok = self.tctx.types.items(.a)[hint_ty];
        if (h_ok != typeck.TY_ERROR and self.tctx.types.items(.tag)[h_ok] != .generic_param) ok_ty = if (typeHasUnknown(self.tctx, h_ok)) try self.unifyTypes(h_ok, ok_val.ty) else h_ok;
        err_ty = self.tctx.types.items(.b)[hint_ty];
    }
    const res_ty = try self.tctx.internResult(self.gpa, ok_ty, err_ty);
    const layout = self.tctx.layoutOf(res_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const z = try self.b.constU64(0);
    try self.b.store64(slot, z, 0); // tag = 0 (Ok)
    if (ok_ty != typeck.TY_VOID) {
        try storeTaggedPayload(self, slot, layout.size, ok_ty, ok_val);
    }
    return .{ .kind = .agg_ptr, .ty = res_ty, .val = slot };
}

pub fn emitResultErr(self: *FnLowerer, err_val: Val, hint_ty: TypeId) !Val {
    var ok_ty: TypeId = typeck.TY_VOID;
    var err_ty = err_val.ty;
    if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty) {
        ok_ty = self.tctx.types.items(.a)[hint_ty];
        const h_err = self.tctx.types.items(.b)[hint_ty];
        if (h_err != typeck.TY_ERROR and self.tctx.types.items(.tag)[h_err] != .generic_param) err_ty = if (typeHasUnknown(self.tctx, h_err)) try self.unifyTypes(h_err, err_val.ty) else h_err;
    }
    const res_ty = try self.tctx.internResult(self.gpa, ok_ty, err_ty);
    const layout = self.tctx.layoutOf(res_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const one = try self.b.constU64(1);
    try self.b.store64(slot, one, 0); // tag = 1 (Err)
    if (err_ty != typeck.TY_VOID) {
        const payload = if (err_val.ty != err_ty and self.isAnyhowError(err_ty)) try self.eraseError(err_val, err_ty) else err_val;
        try storeTaggedPayload(self, slot, layout.size, err_ty, payload);
    }
    return .{ .kind = .agg_ptr, .ty = res_ty, .val = slot };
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

pub fn lowerUnary(self: *FnLowerer, op_tok: u32, rhs_node: NodeIndex, is_mut_flag: u32, hint_ty: TypeId) anyerror!Val {
    const op_tag = self.lexed().tokens.items(.tag)[op_tok];
    switch (op_tag) {
        .minus => {
            var v = try self.lowerExprWithHint(rhs_node, hint_ty);
            const target = self.tctx.derefType(v.ty);
            if (self.tctx.types.items(.tag)[v.ty] == .ref_imm and (self.tctx.isInt(target) or self.tctx.isFloat(target)))
                v = try self.emitLoadTyped(v.val, 0, target);
            if (self.recovering and v.ty == typeck.TY_ERROR) return self.poisonVal();
            if (self.tctx.wrappingInner(v.ty)) |inner| {
                if (!self.tctx.isInt(inner)) return error.UnsupportedConstruct;
                const x = try self.emitLoadTyped(v.val, 0, inner);
                const result: Val = if (x.kind == .int128)
                    try self.negate128(x)
                else
                    .{ .kind = .scalar, .ty = inner, .val = try self.b.sub(try self.b.constU64(0), x.val) };
                return self.wrappingValue(v.ty, result);
            }
            if (v.kind == .int128) return self.negate128(v);
            if (self.tctx.isFloat(v.ty)) return .{ .kind = .scalar, .ty = v.ty, .val = try self.b.fneg(v.val) };
            const z = try self.b.constU64(0);
            return .{ .kind = .scalar, .ty = v.ty, .val = try self.b.sub(z, try self.toScalar(v)) };
        },
        .bang => {
            var v = try self.lowerExprWithHint(rhs_node, hint_ty);
            const target = self.tctx.derefType(v.ty);
            if (self.tctx.types.items(.tag)[v.ty] == .ref_imm and (self.tctx.isInt(target) or target == typeck.TY_BOOL))
                v = try self.emitLoadTyped(v.val, 0, target);
            if (self.recovering and v.ty == typeck.TY_ERROR) return self.poisonVal();
            if (self.tctx.wrappingInner(v.ty)) |inner| {
                if (!self.tctx.isInt(inner)) return error.UnsupportedConstruct;
                const x = try self.emitLoadTyped(v.val, 0, inner);
                const result: Val = if (x.kind == .int128)
                    try self.wideBinary(.caret, x, try self.const128(inner, std.math.maxInt(u128)))
                else
                    .{ .kind = .scalar, .ty = inner, .val = try self.b.bitXor(x.val, try self.b.constU64(std.math.maxInt(u64))) };
                return self.wrappingValue(v.ty, result);
            }
            if (v.kind == .int128) return self.wideBinary(.caret, v, try self.const128(v.ty, std.math.maxInt(u128)));
            const s = try self.toScalar(v);
            if (v.ty == typeck.TY_BOOL) {
                const z = try self.b.constU64(0);
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, s, z) };
            }
            const all_ones = try self.b.constU64(std.math.maxInt(u64));
            const inv = try self.maskToWidth(try self.b.bitXor(s, all_ones), v.ty);
            return .{ .kind = .scalar, .ty = v.ty, .val = inv };
        },
        .amp, .amp_amp => {
            const is_mut = is_mut_flag == 1;
            const rtag = self.ast().nodes.items(.tag)[rhs_node];
            if (rtag == .expr_struct_lit and self.tctx.isDstRef(hint_ty)) {
                if (is_mut != (self.tctx.types.items(.tag)[hint_ty] == .ref_mut)) return error.UnsupportedConstruct;
                const a = self.ast();
                return self.lowerStructLit(a.nodes.items(.main_tok)[rhs_node], a.nodes.items(.lhs)[rhs_node], a.nodes.items(.rhs)[rhs_node], hint_ty);
            }

            // `&s[a..b]` or `&s[match_val]` (`Index<Match>` for `[u8]` / `str` / `Vec<u8>`)!
            if (rtag == .expr_index) {
                const base_node = self.ast().nodes.items(.lhs)[rhs_node];
                const idx_node = self.ast().nodes.items(.rhs)[rhs_node];
                if (self.ast().nodes.items(.tag)[idx_node] == .expr_range) {
                    const base_hint: TypeId = if (self.tctx.sliceElemType(hint_ty)) |elem|
                        try self.tctx.internSlice(self.gpa, elem)
                    else
                        typeck.TY_ERROR;
                    var view = try self.lowerSliceRangeWithHint(base_node, idx_node, base_hint, is_mut);
                    if (is_mut) view.ty = try self.mutableSliceRef(view.ty);
                    return view;
                }
                return self.lowerIndexReference(base_node, idx_node, is_mut);
            }

            if (rtag == .expr_array and self.isEmptyArrayInit(rhs_node)) {
                const array = try self.lowerExprWithHint(rhs_node, hint_ty);
                if (self.recovering and array.ty == typeck.TY_ERROR) return self.poisonVal();
                return self.coercePair(try self.referenceValue(array, is_mut), hint_ty);
            }

            // Promote the array itself, never the address of an entry alloca.
            if (!is_mut and rtag == .expr_array) {
                const inner = self.tctx.derefType(hint_ty);
                const elem = self.tctx.sliceElemType(hint_ty) orelse if (inner < self.tctx.types.len and self.tctx.types.items(.tag)[inner] == .array)
                    self.tctx.types.items(.a)[inner]
                else
                    typeck.TY_U8;
                if (try self.tryPromoteArray(rhs_node, elem)) |promoted|
                    return self.coercePair(promoted, hint_ty);
                if (elem != typeck.TY_U8 and self.tctx.sliceElemType(hint_ty) != null)
                    return self.coerceToByteSlice(try self.lowerExprWithHint(rhs_node, hint_ty));
            }

            const place: ?LvalueAddr = blk: {
                const a = self.ast();
                var target = rhs_node;
                while (a.nodes.items(.tag)[target] == .expr_paren) target = a.nodes.items(.lhs)[target];
                if (a.nodes.items(.tag)[target] == .expr_unary and
                    self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[target]] == .star)
                {
                    const operand = try self.lowerExpr(a.nodes.items(.lhs)[target]);
                    if (self.recovering and operand.ty == typeck.TY_ERROR) return self.poisonVal();
                    if (is_mut and self.tctx.types.items(.tag)[operand.ty] == .box_ty and self.tctx.types.items(.b)[operand.ty] == 1) return error.UnsupportedConstruct;
                    // Keep the returned reference intact, including slice or dyn metadata.
                    if (try self.overloadedDeref(operand, is_mut)) |projected| return projected;
                    if (!is_mut and operand.kind == .agg_ptr and operand.ty < self.tctx.types.len and
                        self.tctx.types.items(.tag)[operand.ty] == .cow_ty)
                    {
                        var view = try self.coerceToByteSlice(operand);
                        if (self.tctx.types.items(.a)[operand.ty] == typeck.TY_STR)
                            view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
                        return view;
                    }
                    if (operand.kind == .agg_ptr and operand.ty < self.tctx.types.len and
                        self.tctx.types.items(.tag)[operand.ty] == .vec_ty)
                    {
                        if (try self.borrowBuffer(operand.ty, operand.val, hint_ty, is_mut)) |view| return view;
                    }
                    break :blk try self.derefPlace(operand);
                }
                break :blk try self.lowerPlaceAddr(target, if (is_mut) .mutable else .shared);
            };
            if (place) |lv| {
                if (lv.tail_len != null) return self.borrowUnsizedPlace(lv, is_mut);
                // Dereferencing String produces str even without an expected type
                // (e.g. iter().map(|s| &**s)). An ordinary &*s on &String
                // still borrows the String descriptor.
                if (!is_mut and lv.deref_string)
                    return self.coercePair(.{ .kind = .agg_ptr, .ty = lv.ty, .val = lv.ptr }, try self.tctx.internRef(self.gpa, typeck.TY_STR, false));
                if (!is_mut and lv.ty < self.tctx.types.len and self.tctx.types.items(.tag)[lv.ty] == .string_ty and
                    self.tctx.derefType(hint_ty) == typeck.TY_STR)
                    return self.coercePair(.{ .kind = .agg_ptr, .ty = lv.ty, .val = lv.ptr }, hint_ty);
                if (lv.ty < self.tctx.types.len and self.tctx.types.items(.tag)[lv.ty] == .cow_ty and
                    (self.tctx.sliceElemType(hint_ty) != null or (rtag == .expr_unary and
                        self.lexed().tokens.items(.tag)[self.ast().nodes.items(.main_tok)[rhs_node]] == .star)))
                {
                    return self.coerceToByteSlice(.{ .kind = .agg_ptr, .ty = lv.ty, .val = lv.ptr });
                }
                if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[lv.ty] == .ref_mut and
                    self.tctx.types.items(.tag)[hint_ty] == (if (is_mut) typeck.TypeTag.ref_mut else typeck.TypeTag.ref_imm) and
                    self.tctx.derefType(lv.ty) == self.tctx.derefType(hint_ty))
                    return self.emitLoadTyped(lv.ptr, 0, hint_ty);
                if (try self.borrowBuffer(lv.ty, lv.ptr, hint_ty, is_mut)) |view| return view;
                const ref_ty = try self.tctx.internRef(self.gpa, lv.ty, is_mut);
                if (self.tctx.isFatDyn(ref_ty) or self.tctx.isFatSlice(ref_ty)) return self.emitLoadTyped(lv.ptr, 0, ref_ty);
                return .{ .kind = .scalar, .ty = ref_ty, .val = lv.ptr };
            }
            // Apply slice coercion after a local closure call produces its owned result.
            const is_closure_call = rtag == .expr_call and blk: {
                const callee = self.ast().nodes.items(.lhs)[rhs_node];
                const sym = try self.localPathSym(callee);
                if (sym == .empty) break :blk false;
                const loc = self.lookupLocal(sym) orelse break :blk false;
                const cty = self.tctx.derefAll(loc.ty);
                break :blk cty < self.tctx.types.len and self.tctx.types.items(.tag)[cty] == .closure_ty;
            };
            const inner_hint: TypeId = if (is_closure_call and
                (self.tctx.sliceElemType(hint_ty) != null or self.tctx.derefType(hint_ty) == typeck.TY_STR))
                typeck.TY_ERROR
            else if (self.tctx.sliceElemType(hint_ty)) |elem|
                try self.tctx.internSlice(self.gpa, elem)
            else if (hint_ty != typeck.TY_ERROR)
                self.tctx.derefType(hint_ty)
            else
                typeck.TY_ERROR;
            const v = try self.lowerExprWithHint(rhs_node, inner_hint);
            if (self.recovering and v.ty == typeck.TY_ERROR) return self.poisonVal();
            if (v.lazy_payload_ref) {
                if (is_mut) return error.UnsupportedConstruct;
                return self.coercePair(v, hint_ty);
            }
            if (v.kind == .slice and self.tctx.types.items(.tag)[v.ty] != .box_ty) {
                // Borrow the descriptor itself for a reference to a slice reference.
                if (self.tctx.derefType(hint_ty) == v.ty and hint_ty != v.ty)
                    return self.referenceValue(v, is_mut);
                return v;
            }
            if (v.kind == .agg_ptr) {
                if (!is_mut and self.tctx.types.items(.tag)[v.ty] == .string_ty and self.tctx.derefType(hint_ty) == typeck.TY_STR)
                    return self.coercePair(v, hint_ty);
                if (try self.borrowBuffer(v.ty, v.val, hint_ty, is_mut)) |view| return view;
            }
            // Promote borrowed aggregates in static initializers so references outlive the init frame.
            if (self.active_const) |frame| {
                if (self.res.items.items(.kind)[frame.item] == .static_def and v.kind == .agg_ptr) {
                    const size = self.tctx.layoutOf(v.ty).size;
                    const data = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(@max(size, 1))});
                    if (size != 0) try self.emitCopyBytes(data, v.val, size);
                    const promoted = Val{ .kind = .agg_ptr, .ty = v.ty, .val = data };
                    if (self.tctx.isFatDyn(hint_ty)) return self.coercePair(promoted, hint_ty);
                    return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, v.ty, is_mut), .val = data };
                }
            }
            return self.referenceValue(v, is_mut);
        },
        .star => {
            const byte_array = hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .array and
                self.tctx.types.items(.a)[hint_ty] == typeck.TY_U8;
            const inner_hint: TypeId = if (byte_array)
                try self.tctx.internRef(self.gpa, hint_ty, false)
            else if (self.tctx.sliceElemType(hint_ty)) |elem|
                try self.tctx.internSlice(self.gpa, elem)
            else if (hint_ty != typeck.TY_ERROR)
                self.tctx.derefType(hint_ty)
            else
                typeck.TY_ERROR;
            const operand = try self.lowerExprWithHint(rhs_node, inner_hint);
            if (self.recovering and operand.ty == typeck.TY_ERROR) return self.poisonVal();
            const v = try self.overloadedDeref(operand, false) orelse operand;
            if (v.kind == .slice and v.ty != operand.ty) return v;
            if (byte_array and v.kind == .slice and self.tctx.sliceElemType(v.ty) == typeck.TY_U8 and
                self.tctx.derefType(v.ty) != typeck.TY_STR)
            {
                const n = try self.b.constU64(self.tctx.types.items(.b)[hint_ty]);
                try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, v.len, n));
                return self.copyArray(v.val, hint_ty);
            }
            if (v.ty < self.tctx.types.len and self.tctx.types.items(.tag)[v.ty] == .cow_ty) {
                var view = try self.coerceToByteSlice(v);
                if (self.tctx.types.items(.a)[v.ty] == typeck.TY_STR) view.ty = typeck.TY_STR;
                return view;
            }
            const inner_ty = self.tctx.derefType(v.ty);
            if (inner_ty < self.tctx.types.len and self.tctx.types.items(.tag)[inner_ty] == .array and
                ((v.kind == .scalar and inner_ty != v.ty) or (v.kind == .agg_ptr and inner_ty == v.ty)))
            {
                if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .slice and
                    self.tctx.types.items(.a)[hint_ty] == self.tctx.types.items(.a)[inner_ty])
                {
                    return .{ .kind = .slice, .ty = hint_ty, .val = v.val, .len = try self.b.constU64(self.tctx.types.items(.b)[inner_ty]) };
                }
                if (byte_array and inner_ty != hint_ty) return error.InvalidLiteral;
                return self.copyArray(v.val, inner_ty);
            }
            if (v.kind == .dyn_obj and self.tctx.types.items(.tag)[inner_ty] == .dyn_callable) return v;
            if (v.kind == .dyn_obj) return self.coerceToDynTrait(v, inner_ty);
            if (v.kind == .slice) return .{ .kind = .slice, .ty = inner_ty, .val = v.val, .len = v.len };
            return self.emitLoadTyped(try self.toScalar(v), 0, inner_ty);
        },
        else => return self.lowerExpr(rhs_node),
    }
}

pub fn tryPromoteArray(self: *FnLowerer, node: NodeIndex, elem: TypeId) !?Val {
    const a = self.ast();
    const count = a.nodes.items(.rhs)[node] - a.nodes.items(.lhs)[node];
    const array = try self.tctx.internArray(self.gpa, elem, count);
    var image: std.ArrayList(u8) = .empty;
    defer image.deinit(self.gpa);
    if (!try self.literalImage(node, array, &image)) {
        if (self.tctx.types.items(.tag)[elem] != .enum_ty) return null;
        const elems = a.extra_data.items[a.nodes.items(.lhs)[node]..a.nodes.items(.rhs)[node]];
        for (elems) |en| if (!try appendUnitVariant(self, en, elem, &image)) return null;
    }
    const alignment = @max(self.tctx.layoutOf(elem).@"align", 8);
    if (image.items.len == 0) try image.append(self.gpa, 0);
    const off = try self.out.module.addAlignedRodata(self.gpa, image.items, alignment);
    const ptr = try self.b.strPtr(off, @intCast(image.items.len));
    return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, array, false), .val = ptr };
}

pub fn lowerSliceWithBounds(self: *FnLowerer, base: Val, start_v: ValueId, end_v: ValueId) anyerror!Val {
    return self.sliceAccess(base, parser.null_node, .{ .pair = .{ start_v, end_v } }, .checked);
}

pub fn lowerSliceRange(self: *FnLowerer, base_node: NodeIndex, range_node: NodeIndex) anyerror!Val {
    return self.lowerSliceRangeWithHint(base_node, range_node, typeck.TY_ERROR, false);
}

pub fn lowerSliceRangeWithHint(self: *FnLowerer, base_node: NodeIndex, range_node: NodeIndex, base_hint: TypeId, mutable: bool) anyerror!Val {
    return self.sliceAccess(try self.lowerIndexBase(base_node, base_hint, mutable), range_node, null, .checked);
}

// A valid UTF-8 string can only be split at the end or before a non-continuation byte.
pub fn stringBoundary(self: *FnLowerer, ptr: ValueId, len: ValueId, index: ValueId) !ValueId {
    const check = try self.b.createBlock();
    const done = try self.b.createBlock();
    const valid = self.allocVarId();
    try self.b.writeVar(valid, self.b.current_block, try self.b.cmp(.cmp_eq, index, len));
    try self.b.branch(try self.b.cmp(.cmp_ult, index, len), check, done);
    self.b.switchToBlock(check);
    try self.b.sealBlock(check);
    const byte = try self.b.load8(try self.b.gep(ptr, index, 1), 0);
    const prefix = try self.b.bitAnd(byte, try self.b.constU64(0xc0));
    try self.b.writeVar(valid, check, try self.b.cmp(.cmp_ne, prefix, try self.b.constU64(0x80)));
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return self.b.readVar(valid, done);
}

/// Indexing and get share element strides and bounds. Only indexing traps.
pub fn sliceAccess(self: *FnLowerer, base: Val, index: NodeIndex, bounds: ?union(enum) { pair: [2]ValueId, range: Val }, mode: enum { checked, optional, optional_mut, unchecked, unchecked_mut }) anyerror!Val {
    const mutable = mode == .optional_mut or mode == .unchecked_mut;
    const ty = self.tctx.derefAll(base.ty);
    const is_string = ty == typeck.TY_STR or (ty < self.tctx.types.len and
        (self.tctx.types.items(.tag)[ty] == .string_ty or
            (self.tctx.types.items(.tag)[ty] == .cow_ty and self.tctx.types.items(.a)[ty] == typeck.TY_STR)));
    var ptr = base.val;
    var len = base.len;
    var elem = self.tctx.sliceElemType(base.ty) orelse typeck.TY_U8;
    if (base.kind != .slice) {
        switch (self.tctx.types.items(.tag)[ty]) {
            .array => {
                elem = self.tctx.types.items(.a)[ty];
                len = try self.b.constU64(self.tctx.types.items(.b)[ty]);
            },
            .vec_ty, .string_ty => {
                if (!is_string) elem = self.tctx.types.items(.a)[ty];
                ptr = try self.b.load64(base.val, 0);
                len = try self.b.load64(base.val, 8);
            },
            .cow_ty => {
                if (mutable) return error.UnsupportedConstruct;
                const view = try self.coerceToByteSlice(base);
                if (!is_string) elem = self.tctx.sliceElemType(view.ty) orelse typeck.TY_U8;
                ptr = view.val;
                len = view.len;
            },
            else => return error.UnsupportedConstruct,
        }
    }
    const nodes = self.ast().nodes;
    var start: ValueId = undefined;
    var end: ?ValueId = null;
    var inclusive = false;
    if (bounds != null and bounds.? == .pair) {
        start = bounds.?.pair[0];
        end = bounds.?.pair[1];
    } else if (bounds == null and nodes.items(.tag)[index] == .expr_range) {
        const lo = nodes.items(.lhs)[index];
        const hi = nodes.items(.rhs)[index];
        start = if (lo == parser.null_node) try self.b.constU64(0) else try self.toScalar(try self.lowerExpr(lo));
        end = if (hi == parser.null_node) len else try self.toScalar(try self.lowerExpr(hi));
        inclusive = self.lexed().tokens.items(.tag)[nodes.items(.main_tok)[index]] == .dot_dot_eq;
    } else {
        const idx = if (bounds) |given| given.range else try self.lowerExpr(index);
        if (idx.ty < self.tctx.types.len and self.tctx.types.items(.tag)[idx.ty] == .range_ty) {
            const shape = self.tctx.rangeKind(idx.ty);
            start = if (shape.hasStart()) try self.b.load64(idx.val, 0) else try self.b.constU64(0);
            end = if (shape.hasEnd()) try self.b.load64(idx.val, self.tctx.rangeStride(idx.ty)) else len;
            inclusive = shape.isInclusive();
        } else start = try self.toScalar(idx);
    }

    const address = try self.b.gep(ptr, start, @max(self.tctx.layoutOf(elem).size, 1));
    var ok: ValueId = undefined;
    var result: Val = undefined;
    if (end) |last| {
        const within = try self.b.cmp(if (inclusive) .cmp_ult else .cmp_ule, last, len);
        // Advance only an in-bounds inclusive endpoint. In particular, get(..=usize::MAX)
        // must reject the range without wrapping its end to the first byte.
        const stop = if (inclusive) try self.b.add(last, try self.b.select(.u64, within, try self.b.constU64(1), try self.b.constU64(0))) else last;
        ok = try self.b.bitAnd(within, try self.b.cmp(.cmp_ule, start, stop));
        if (is_string) {
            const begin_ok = try self.stringBoundary(ptr, len, start);
            const end_ok = try self.stringBoundary(ptr, len, stop);
            ok = try self.b.bitAnd(ok, try self.b.bitAnd(begin_ok, end_ok));
        }
        const inner = if (is_string) typeck.TY_STR else try self.tctx.internSlice(self.gpa, elem);
        result = .{ .kind = .slice, .ty = try self.tctx.internRef(self.gpa, inner, mutable), .val = address, .len = try self.b.sub(stop, start) };
    } else {
        ok = try self.b.cmp(.cmp_ult, start, len);
        result = .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, mutable), .val = address };
    }
    if (mode != .optional and mode != .optional_mut) {
        if (mode == .checked) try self.emitBoundsCheck(ok);
        return result;
    }
    const opt = try self.tctx.internOption(self.gpa, result.ty);
    const slot = try self.emitEntryAlloca(self.tctx.layoutOf(opt).size, 8);
    try self.b.store64(slot, ok, 0);
    try self.emitStoreTyped(slot, 8, result.ty, result);
    return .{ .kind = .agg_ptr, .ty = opt, .val = slot };
}

pub fn pair128(ty: TypeId, lo: ValueId, hi: ValueId) Val {
    return .{ .kind = .int128, .ty = ty, .val = lo, .len = hi };
}

pub fn const128(self: *FnLowerer, ty: TypeId, bits: u128) !Val {
    return pair128(ty, try self.b.constU64(@truncate(bits)), try self.b.constU64(@truncate(bits >> 64)));
}

pub fn widen(self: *FnLowerer, v: Val, ty: TypeId) !Val {
    if (v.kind == .int128) return pair128(ty, v.val, v.len);
    const lo = try self.toScalar(v);
    const hi = if (self.tctx.isSigned(v.ty)) try self.b.asr(lo, try self.b.constU64(63)) else try self.b.constU64(0);
    return pair128(ty, lo, hi);
}

pub fn select128(self: *FnLowerer, cond: ValueId, x: Val, y: Val) !Val {
    return pair128(x.ty, try self.b.select(.u64, cond, x.val, y.val), try self.b.select(.u64, cond, x.len, y.len));
}

pub fn negate128(self: *FnLowerer, x: Val) !Val {
    const b = &self.b;
    const z = try b.constU64(0);
    return pair128(x.ty, try b.sub(z, x.val), try b.sub(try b.sub(z, x.len), try b.subsB(z, x.val)));
}

pub fn wideAddSub(self: *FnLowerer, x: Val, y: Val, sub: bool, overflow: ?*ValueId) !Val {
    const b = &self.b;
    const lo = if (sub) try b.sub(x.val, y.val) else try b.add(x.val, y.val);
    const carry = if (sub) try b.subsB(x.val, y.val) else try b.addsC(x.val, y.val);
    const upper = if (sub) try b.sub(x.len, y.len) else try b.add(x.len, y.len);
    const hi = if (sub) try b.sub(upper, carry) else try b.add(upper, carry);
    if (overflow) |out| {
        const first = if (sub) try b.subsB(x.len, y.len) else try b.addsC(x.len, y.len);
        const second = if (sub) try b.subsB(upper, carry) else try b.addsC(upper, carry);
        out.* = try b.bitOr(first, second);
    }
    return pair128(x.ty, lo, hi);
}

pub fn wideBinary(self: *FnLowerer, op: lexer.TokenTag, lhs: Val, rhs: Val) anyerror!Val {
    return self.wideBinaryMode(op, lhs, rhs, false);
}

pub fn wideBinaryMode(self: *FnLowerer, op: lexer.TokenTag, lhs: Val, rhs: Val, wrapping: bool) anyerror!Val {
    const b = &self.b;
    const ty = if (lhs.kind == .int128) lhs.ty else rhs.ty;
    const signed = ty == typeck.TY_I128;
    const x = try self.widen(lhs, ty);
    const y = try self.widen(rhs, ty);
    switch (op) {
        .plus, .plus_eq => return self.wideAddSub(x, y, false, null),
        .minus, .minus_eq => return self.wideAddSub(x, y, true, null),
        .star, .star_eq => {
            const cross = try b.add(try b.mul(x.len, y.val), try b.mul(x.val, y.len));
            return pair128(ty, try b.mul(x.val, y.val), try b.add(cross, try b.umulh(x.val, y.val)));
        },
        .amp, .amp_eq => return pair128(ty, try b.bitAnd(x.val, y.val), try b.bitAnd(x.len, y.len)),
        .pipe, .pipe_eq => return pair128(ty, try b.bitOr(x.val, y.val), try b.bitOr(x.len, y.len)),
        .caret, .caret_eq => return pair128(ty, try b.bitXor(x.val, y.val), try b.bitXor(x.len, y.len)),
        .shl, .shl_eq, .shr, .shr_eq => {
            const z = try b.constU64(0);
            const mask = try b.constU64(63);
            const n = try b.bitAnd(y.val, mask);
            const large = try b.bitAnd(y.val, try b.constU64(64));
            // Both select arms execute. Keep every limb shift in 0..63,
            // then discard the cross-limb carry when n == 0 (shift 0 or 64).
            const back = try b.bitAnd(try b.sub(z, n), mask);
            if (op == .shl or op == .shl_eq) {
                const low = try b.shl(x.val, n);
                const carry = try b.select(.u64, n, try b.lsr(x.val, back), z);
                return pair128(ty, try b.select(.u64, large, z, low), try b.select(.u64, large, low, try b.bitOr(try b.shl(x.len, n), carry)));
            }
            const high = if (signed) try b.asr(x.len, n) else try b.lsr(x.len, n);
            const fill = if (signed) try b.asr(x.len, try b.constU64(63)) else z;
            const carry = try b.select(.u64, n, try b.shl(x.len, back), z);
            return pair128(ty, try b.select(.u64, large, high, try b.bitOr(try b.lsr(x.val, n), carry)), try b.select(.u64, large, fill, high));
        },
        .slash, .slash_eq, .percent, .percent_eq => {
            const z = try b.constU64(0);
            try self.emitBoundsCheck(try b.cmp(.cmp_ne, try b.bitOr(y.val, y.len), z));
            const rem = op == .percent or op == .percent_eq;
            const nx = if (signed) try b.cmp(.cmp_lt, x.len, z) else z;
            const ny = if (signed) try b.cmp(.cmp_lt, y.len, z) else z;
            if (signed and !wrapping) {
                const min = try self.emitGenericEq(x, try self.const128(ty, 1 << 127));
                const neg_one = try self.emitGenericEq(y, try self.const128(ty, std.math.maxInt(u128)));
                try self.emitBoundsCheck(try b.cmp(.cmp_eq, try b.bitAnd(min, neg_one), z));
            }
            const a = if (signed) try self.select128(nx, try self.negate128(x), x) else x;
            const d = if (signed) try self.select128(ny, try self.negate128(y), y) else y;
            const slot = try self.emitEntryAlloca(32, 8);
            _ = try b.call(try self.helper(.udiv128), .void, &.{ slot, a.val, a.len, d.val, d.len });
            const result = try self.emitLoadTyped(slot, if (rem) 16 else 0, ty);
            if (!signed) return result;
            return self.select128(if (rem) nx else try b.bitXor(nx, ny), try self.negate128(result), result);
        },
        .eq_eq, .bang_eq, .lt, .gt, .lt_eq, .gt_eq => {
            const swap = op == .gt or op == .gt_eq;
            const a = if (swap) y else x;
            const d = if (swap) x else y;
            const same = try b.cmp(.cmp_eq, a.len, d.len);
            const result = if (op == .eq_eq or op == .bang_eq)
                try b.bitAnd(same, try b.cmp(.cmp_eq, a.val, d.val))
            else
                try b.select(.u64, same, try b.cmp(if (op == .gt_eq or op == .lt_eq) .cmp_ule else .cmp_ult, a.val, d.val), try b.cmp(if (signed) .cmp_lt else .cmp_ult, a.len, d.len));
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (op == .bang_eq) try b.cmp(.cmp_eq, result, try b.constU64(0)) else result };
        },
        else => return error.UnsupportedConstruct,
    }
}

pub fn pow128(self: *FnLowerer, base: Val, exponent: ValueId) !Val {
    const b = &self.b;
    const acc = try self.emitEntryAlloca(16, 8);
    const factor = try self.emitEntryAlloca(16, 8);
    const one = try self.const128(base.ty, 1);
    try self.emitStoreTyped(acc, 0, base.ty, one);
    try self.emitStoreTyped(factor, 0, base.ty, base);
    const exp = self.allocVarId();
    try b.writeVar(exp, b.current_block, exponent);
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const n = try b.readVar(exp, head);
    try b.branch(try b.cmp(.cmp_ne, n, one.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const x = try self.emitLoadTyped(factor, 0, base.ty);
    const r = try self.emitLoadTyped(acc, 0, base.ty);
    const product = try self.wideBinary(.star, r, x);
    try self.emitStoreTyped(acc, 0, base.ty, try self.select128(try b.bitAnd(n, one.val), product, r));
    try self.emitStoreTyped(factor, 0, base.ty, try self.wideBinary(.star, x, x));
    try b.writeVar(exp, body, try b.lsr(n, one.val));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return self.emitLoadTyped(acc, 0, base.ty);
}

// For |x|*|y|, any nonzero term above limb 1 or carry out of
// limb 1 exceeds u128. Signed products must also fit their sign's limit.
pub fn mulOverflow128(self: *FnLowerer, x: Val, y: Val) !ValueId {
    const b = &self.b;
    const z = try b.constU64(0);
    const signed = x.ty == typeck.TY_I128;
    const nx = try b.cmp(.cmp_lt, x.len, z);
    const ny = try b.cmp(.cmp_lt, y.len, z);
    const a = if (signed) try self.select128(nx, try self.negate128(x), x) else x;
    const d = if (signed) try self.select128(ny, try self.negate128(y), y) else y;
    const h = try b.umulh(a.val, d.val);
    const p = try b.mul(a.len, d.val);
    const q = try b.mul(a.val, d.len);
    const hp = try b.add(h, p);
    var overflow = try b.bitAnd(try b.cmp(.cmp_ne, a.len, z), try b.cmp(.cmp_ne, d.len, z));
    overflow = try b.bitOr(overflow, try b.bitOr(try b.umulh(a.len, d.val), try b.umulh(a.val, d.len)));
    overflow = try b.bitOr(overflow, try b.bitOr(try b.addsC(h, p), try b.addsC(hp, q)));
    if (signed) {
        const mag = pair128(typeck.TY_U128, try b.mul(a.val, d.val), try b.add(hp, q));
        const limit = try self.select128(try b.bitXor(nx, ny), try self.const128(mag.ty, 1 << 127), try self.const128(mag.ty, (1 << 127) - 1));
        overflow = try b.bitOr(overflow, (try self.wideBinary(.gt, mag, limit)).val);
    }
    return try b.cmp(.cmp_ne, overflow, z);
}

// Integer operators forward through references. Keep address-valued scalars
// intact for casts, argument passing, raw pointers and ordinary assignment.
fn integerOperand(self: *FnLowerer, value: Val) !Val {
    if (value.ty >= self.tctx.types.len) return value;
    switch (self.tctx.types.items(.tag)[value.ty]) {
        .ref_imm, .ref_mut => {
            const inner = self.tctx.derefType(value.ty);
            if (self.tctx.isInt(inner)) return self.emitLoadTyped(value.val, 0, inner);
        },
        else => {},
    }
    return value;
}

pub fn lowerBinary(self: *FnLowerer, op_tok: u32, lhs_node: NodeIndex, rhs_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    const op_tag = self.lexed().tokens.items(.tag)[op_tok];

    // Short-circuit `&&` and `||` with proper CFG branching.
    if (op_tag == .amp_amp or op_tag == .pipe_pipe) {
        const lv = try self.lowerExpr(lhs_node);
        if (self.recovering and lv.ty == typeck.TY_ERROR) return self.poisonVal();
        const lc = try self.toScalar(lv);
        const rhs_blk = try self.b.createBlock();
        const merge_blk = try self.b.createBlock();
        const res_var = self.allocVarId();

        const short_val = try self.b.constU64(if (op_tag == .pipe_pipe) 1 else 0);
        try self.b.writeVar(res_var, self.b.current_block, short_val);
        if (op_tag == .amp_amp) {
            try self.b.branch(lc, rhs_blk, merge_blk);
        } else {
            try self.b.branch(lc, merge_blk, rhs_blk);
        }

        self.b.switchToBlock(rhs_blk);
        try self.b.sealBlock(rhs_blk);
        const rv = try self.lowerExpr(rhs_node);
        if (self.recovering and rv.ty == typeck.TY_ERROR) return self.poisonVal();
        if (!self.isTerminated()) {
            try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(rv));
            try self.b.jump(merge_blk);
        }

        self.b.switchToBlock(merge_blk);
        try self.b.sealBlock(merge_blk);
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.readVar(res_var, merge_blk) };
    }

    var lhs_hint = if (self.tctx.isInt128(hint_ty) or self.tctx.wrappingInner(hint_ty) != null) hint_ty else typeck.TY_ERROR;
    // For Wrapping(1) + typed_rhs, inspect types without evaluating rhs first.
    const tree = self.ast();
    if (lhs_hint == typeck.TY_ERROR and tree.nodes.items(.tag)[lhs_node] == .expr_call and op_tag != .shl and op_tag != .shr) {
        const callee = tree.nodes.items(.lhs)[lhs_node];
        if (tree.nodes.items(.tag)[callee] == .expr_path) {
            const path = self.collectPathSegments(tree.nodes.items(.lhs)[callee], tree.nodes.items(.rhs)[callee]);
            if (path.len > 0 and std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "Wrapping")) {
                if (try self.hintReceiverType(rhs_node, &.{}, rhs_node)) |ty| {
                    if (self.tctx.wrappingInner(ty) != null) lhs_hint = ty;
                }
            }
        }
    }
    const lv = try integerOperand(self, try self.lowerExprWithHint(lhs_node, lhs_hint));
    if (self.recovering and lv.ty == typeck.TY_ERROR) return self.poisonVal();
    if (self.tctx.wrappingInner(lv.ty)) |inner| {
        // Snapshot the left operand before the right operand can mutate it.
        const x = try self.emitLoadTyped(lv.val, 0, inner);
        const rhs = try self.lowerExprWithHint(rhs_node, wrappingRhsHint(op_tag, lv.ty));
        if (self.recovering and rhs.ty == typeck.TY_ERROR) return self.poisonVal();
        const result = try self.wrappingBinary(op_tag, x, rhs);
        if (result.ty == typeck.TY_BOOL) return result;
        return self.wrappingValue(lv.ty, result);
    }
    if (self.tctx.structNameSym(lv.ty)) |owner| {
        const names: ?[2][]const u8 = switch (op_tag) {
            .pipe => .{ "BitOr", "bitor" },
            .amp => .{ "BitAnd", "bitand" },
            .caret => .{ "BitXor", "bitxor" },
            else => null,
        };
        if (names) |pair| dispatch: {
            const trait = self.ws.interner.lookup(pair[0]) orelse break :dispatch;
            const name = self.ws.interner.lookup(pair[1]) orelse break :dispatch;
            const item = self.lookupTraitMethod(lv.ty, owner, trait, name) orelse break :dispatch;
            return self.emitGenericItemCall(item, lv.ty, lv, &.{rhs_node}, null, hint_ty);
        }
    }
    const rv = try integerOperand(self, try self.lowerExprWithHint(rhs_node, lv.ty));
    if (self.recovering and rv.ty == typeck.TY_ERROR) return self.poisonVal();
    if (lv.kind == .int128 or (rv.kind == .int128 and op_tag != .shl and op_tag != .shr))
        return self.wideBinary(op_tag, lv, rv);

    const equality = op_tag == .eq_eq or op_tag == .bang_eq;
    const ordering = op_tag == .lt or op_tag == .gt or op_tag == .lt_eq or op_tag == .gt_eq;
    if ((equality or ordering) and (isRawPointer(self.tctx, lv.ty) or isRawPointer(self.tctx, rv.ty))) {
        // Raw pointers compare unsigned addresses. Metadata breaks address ties.
        var result = try self.integerBinary(op_tag, typeck.TY_USIZE, lv.val, rv.val);
        if (lv.kind == .slice or rv.kind == .slice) {
            if (lv.kind != .slice or rv.kind != .slice) return error.UnsupportedConstruct;
            const same = try self.b.cmp(.cmp_eq, lv.val, rv.val);
            const metadata = try self.integerBinary(op_tag, typeck.TY_USIZE, lv.len, rv.len);
            result.val = try self.b.select(.u64, same, metadata.val, result.val);
        }
        return result;
    }

    if (equality) {
        const base_ty = self.tctx.derefAll(lv.ty);
        if (lv.kind == .slice or rv.kind == .slice or lv.kind == .agg_ptr or rv.kind == .agg_ptr or
            @import("stdlib.zig").netOwner(self, base_ty) == .SocketAddr or
            self.tctx.derefType(lv.ty) != lv.ty or self.tctx.derefType(rv.ty) != rv.ty)
        {
            var eq_v = try self.emitGenericEq(lv, rv);
            if (op_tag == .bang_eq) {
                const z = try self.b.constU64(0);
                eq_v = try self.b.cmp(.cmp_eq, eq_v, z);
            }
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = eq_v };
        }
    }

    if (ordering and (lv.kind == .agg_ptr or lv.kind == .slice or self.tctx.derefType(lv.ty) != lv.ty)) {
        const reverse = op_tag == .gt or op_tag == .gt_eq;
        const x = if (reverse) rv else lv;
        const y = if (reverse) lv else rv;
        const result = if (op_tag == .lt_eq or op_tag == .gt_eq) blk: {
            const order = try self.compareKeys(x, y);
            break :blk try self.b.bitOr(order.less, order.equal);
        } else try self.emitGenericLt(x, y);
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = result };
    }

    const a_val = try self.toScalar(lv);
    const b_val = try self.toScalar(rv);
    const res_ty = if (lv.ty != typeck.TY_ERROR) lv.ty else rv.ty;
    if (self.tctx.isFloat(res_ty) or self.tctx.isFloat(rv.ty)) {
        return switch (op_tag) {
            .plus => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = try self.b.fadd(a_val, b_val) },
            .minus => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = try self.b.fsub(a_val, b_val) },
            .star => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = try self.b.fmul(a_val, b_val) },
            .slash => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = try self.b.fdiv(a_val, b_val) },
            .eq_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_eq, a_val, b_val) },
            .bang_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_ne, a_val, b_val) },
            .lt => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_lt, a_val, b_val) },
            .lt_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_le, a_val, b_val) },
            .gt => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_lt, b_val, a_val) },
            .gt_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.fcmp_le, b_val, a_val) },
            else => .{ .kind = .scalar, .ty = typeck.TY_F64, .val = a_val },
        };
    }
    return self.integerBinary(op_tag, res_ty, a_val, b_val);
}

pub fn wrappingValue(self: *FnLowerer, ty: TypeId, inner: Val) anyerror!Val {
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(@max(layout.size, 1), @max(layout.@"align", 1));
    try self.emitStoreTyped(slot, 0, self.tctx.wrappingInner(ty) orelse return error.UnsupportedConstruct, inner);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn isShift(op: lexer.TokenTag) bool {
    return op == .shl or op == .shr or op == .shl_eq or op == .shr_eq;
}

pub fn wrappingRhsHint(op: lexer.TokenTag, ty: TypeId) TypeId {
    return if (isShift(op)) typeck.TY_USIZE else ty;
}

pub fn wrappingBinary(self: *FnLowerer, op: lexer.TokenTag, x: Val, rhs: Val) anyerror!Val {
    const shift = isShift(op);
    const y = if (shift) rhs else blk: {
        const inner = self.tctx.wrappingInner(rhs.ty) orelse return error.UnsupportedConstruct;
        if (inner != x.ty) return error.UnsupportedConstruct;
        break :blk try self.emitLoadTyped(rhs.val, 0, inner);
    };
    if (x.kind == .int128) return self.wideBinaryMode(op, x, y, true);
    if (x.kind != .scalar or y.kind != .scalar) return error.UnsupportedConstruct;
    const b = &self.b;
    var operand = y.val;
    if (shift) {
        const bits = self.tctx.layoutOf(x.ty).size * 8;
        operand = try b.bitAnd(y.val, try b.constU64(bits - 1));
    } else if (op == .slash or op == .slash_eq or op == .percent or op == .percent_eq) {
        try self.emitBoundsCheck(try b.cmp(.cmp_ne, y.val, try b.constU64(0)));
        if (self.tctx.isSigned(x.ty) and self.tctx.layoutOf(x.ty).size == 8) {
            // MIN / -1 wraps to MIN and MIN % -1 is zero. Avoid a hardware trap.
            const min = try b.cmp(.cmp_eq, x.val, try b.constU64(1 << 63));
            const neg_one = try b.cmp(.cmp_eq, y.val, try b.constU64(std.math.maxInt(u64)));
            operand = try b.select(.u64, try b.bitAnd(min, neg_one), try b.constU64(1), y.val);
        }
    }
    return self.integerBinary(op, x.ty, x.val, operand);
}

pub fn assignWrapping(self: *FnLowerer, op: lexer.TokenTag, ptr: ValueId, inner: TypeId, rhs: Val) anyerror!Val {
    if (self.recovering and rhs.ty == typeck.TY_ERROR) return self.poisonVal();
    const x = try self.emitLoadTyped(ptr, 0, inner);
    try self.emitStoreTyped(ptr, 0, inner, try self.wrappingBinary(op, x, rhs));
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub fn integerBinary(self: *FnLowerer, op_tag: lexer.TokenTag, res_ty: TypeId, a_val: ValueId, b_val: ValueId) anyerror!Val {
    const signed = self.tctx.isSigned(res_ty);

    return switch (op_tag) {
        .plus, .plus_eq => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.add(a_val, b_val) },
        .minus, .minus_eq => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.sub(a_val, b_val) },
        .star, .star_eq => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.mul(a_val, b_val) },
        .slash, .slash_eq => .{ .kind = .scalar, .ty = res_ty, .val = if (signed) try self.b.sdiv(a_val, b_val) else try self.b.udiv(a_val, b_val) },
        .percent, .percent_eq => .{
            .kind = .scalar,
            .ty = res_ty,
            .val = if (signed) blk: {
                const q = try self.b.sdiv(a_val, b_val);
                const prod = try self.b.mul(q, b_val);
                break :blk try self.b.sub(a_val, prod);
            } else try self.b.urem(a_val, b_val),
        },
        .amp, .amp_eq => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.bitAnd(a_val, b_val) },
        .pipe, .pipe_eq => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.bitOr(a_val, b_val) },
        .caret, .caret_eq => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.bitXor(a_val, b_val) },
        .shl, .shl_eq => .{ .kind = .scalar, .ty = res_ty, .val = try self.maskToWidth(try self.b.shl(a_val, b_val), res_ty) },
        .shr, .shr_eq => .{ .kind = .scalar, .ty = res_ty, .val = if (signed) try self.b.asr(a_val, b_val) else try self.b.lsr(a_val, b_val) },
        .eq_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, a_val, b_val) },
        .bang_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_ne, a_val, b_val) },
        .lt => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_lt else .cmp_ult, a_val, b_val) },
        .lt_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, a_val, b_val) },
        .gt => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_lt else .cmp_ult, b_val, a_val) },
        .gt_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, b_val, a_val) },
        else => return error.UnsupportedConstruct,
    };
}

pub const LvalueAddr = struct {
    ptr: ValueId,
    ty: TypeId,
    // Metadata belongs to the reference, never to the inline tail bytes.
    tail_len: ?ValueId = null,
    deref_string: bool = false,
};

pub fn borrowUnsizedPlace(self: *FnLowerer, place: LvalueAddr, mutable: bool) !Val {
    const ty = try self.tctx.internRef(self.gpa, place.ty, mutable);
    return .{ .kind = .slice, .ty = ty, .val = place.ptr, .len = place.tail_len orelse return error.UnsupportedConstruct };
}

pub const PlaceUse = enum { shared, mutable, receiver };

const MethodRecvPlace = struct {
    owner: ?*FnLowerer = null,
    ptr: ValueId = NONE,
    ty: TypeId = typeck.TY_ERROR,
};

threadlocal var method_recv_place: MethodRecvPlace = .{};

pub fn takeMethodRecvPlace(self: *FnLowerer, target: TypeId) ?ValueId {
    const place = method_recv_place;
    if (place.owner != self or place.ty != target or place.ptr == NONE) return null;
    method_recv_place = .{};
    return place.ptr;
}

pub fn lowerPlaceAddr(self: *FnLowerer, node: NodeIndex, use: PlaceUse) anyerror!?LvalueAddr {
    const addr = try lowerPlaceAddrImpl(self, node, use);
    if (use == .receiver) {
        method_recv_place = .{};
        if (addr) |lv| {
            if (self.tctx.types.items(.tag)[lv.ty] == .box_ty and self.tctx.isFatDyn(lv.ty))
                method_recv_place = .{ .owner = self, .ptr = lv.ptr, .ty = lv.ty };
        }
    }
    return addr;
}

fn lowerPlaceAddrImpl(self: *FnLowerer, node: NodeIndex, use: PlaceUse) anyerror!?LvalueAddr {
    const shared = use == .shared;
    const a = self.ast();
    const tag = a.nodes.items(.tag)[node];
    const main_tok = a.nodes.items(.main_tok)[node];
    const lhs = a.nodes.items(.lhs)[node];
    const rhs = a.nodes.items(.rhs)[node];

    switch (tag) {
        .expr_paren => return self.lowerPlaceAddr(lhs, use),
        .expr_path => {
            const segs = self.collectPathSegments(lhs, rhs);
            if (segs.len == 0) return null;
            const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[segs.len - 1]));
            const local = if (segs.len == 1) self.lookupLocal(sym) else null;
            const loc = local orelse {
                const item = if (segs.len == 1)
                    self.lookupScopedConst(sym) orelse return null
                else blk: {
                    const scope = try self.moduleScope(segs.toks[0 .. segs.len - 1]) orelse return null;
                    break :blk self.res.lookupInScope(scope, sym) orelse return null;
                };
                if (self.res.items.items(.kind)[item] != .static_def) return null;
                const fi = self.res.items.items(.file_id)[item];
                const decl = self.res.items.items(.ast_node)[item];
                const kw = self.ws.files.items(.ast)[fi].nodes.items(.main_tok)[decl];
                if (!shared and self.ws.files.items(.lexed)[fi].tokens.items(.tag)[kw + 1] != .kw_mut) return null;
                const place = try self.lowerItemAccess(item, true, typeck.TY_ERROR);
                if (place.lazy_payload_ref) return null;
                return .{ .ptr = place.val, .ty = place.ty };
            };
            if (loc.iterator_handle) |ptr| return .{ .ptr = ptr, .ty = self.tctx.derefType(loc.ty) };
            if (loc.kind == .agg_slot or loc.kind == .slice_slot or loc.kind == .dyn_slot) {
                return .{ .ptr = loc.slot_a, .ty = loc.ty };
            }
            // Projecting a raw pointer local here would dispatch methods
            // on its aggregate pointee instead of the pointer itself.
            if (use == .receiver) {
                const local_tag = self.tctx.types.items(.tag)[loc.ty];
                if (local_tag == .ptr_const or local_tag == .ptr_mut) return null;
            }
            if (loc.kind == .scalar_slot) {
                if (isPtrType(self.tctx, loc.ty) and self.tctx.types.items(.tag)[loc.ty] != .box_ty) {
                    return .{
                        .ptr = try self.b.load64(loc.slot_a, 0),
                        .ty = self.tctx.derefType(loc.ty),
                    };
                }
                return .{ .ptr = loc.slot_a, .ty = loc.ty };
            }
            if (loc.kind == .scalar_var and isPtrType(self.tctx, loc.ty)) {
                return .{
                    .ptr = try self.b.readVar(loc.slot_a, self.b.current_block),
                    .ty = self.tctx.derefType(loc.ty),
                };
            }
            return null;
        },
        .expr_unary => {
            if (self.lexed().tokens.items(.tag)[main_tok] == .star) {
                const operand = try self.lowerExpr(lhs);
                const pv = try self.overloadedDeref(operand, use == .mutable) orelse operand;
                if (self.tctx.isDstRef(pv.ty)) return try self.derefPlace(pv);
                if (pv.kind == .slice or (pv.ty < self.tctx.types.len and self.tctx.types.items(.tag)[pv.ty] == .cow_ty)) return null;
                return try self.derefPlace(pv);
            }
            return null;
        },
        .expr_field => {
            const base_lv = (try self.lowerPlaceAddr(lhs, use)) orelse blk: {
                const bv = try self.lowerExpr(lhs);
                if (self.tctx.isDstRef(bv.ty)) break :blk try self.derefPlace(bv);
                break :blk LvalueAddr{ .ptr = try self.toScalar(bv), .ty = self.tctx.derefType(bv.ty) };
            };
            return self.applyFieldOffset(base_lv, main_tok);
        },
        .expr_index => {
            if (a.nodes.items(.tag)[rhs] == .expr_range) return null;
            const reference = try self.lowerIndexReference(lhs, rhs, use == .mutable);
            if (reference.kind == .slice) return null;
            return .{ .ptr = reference.val, .ty = self.tctx.derefType(reference.ty) };
        },
        else => return null,
    }
}

pub fn requireMutablePath(self: *FnLowerer, initial: TypeId, target: TypeId) !void {
    var source = initial;
    while (source != target) {
        switch (self.tctx.types.items(.tag)[source]) {
            .ref_mut => {},
            .box_ty => if (self.tctx.types.items(.b)[source] == 1) return error.UnsupportedConstruct,
            else => return error.UnsupportedConstruct,
        }
        source = self.tctx.derefType(source);
    }
}

pub fn lowerIndexBase(self: *FnLowerer, node: NodeIndex, hint: TypeId, mutable: bool) anyerror!Val {
    var base = try self.lowerExprWithHint(node, hint);
    if (self.recovering and base.ty == typeck.TY_ERROR) return self.poisonVal();
    var depth: usize = 0;
    while (base.kind != .slice) {
        const ty = self.tctx.derefAll(base.ty);
        // derefAll stops at the primitive &[u8], before the unsized slice.
        if (ty == typeck.TY_SLICE_U8 and !mutable) return self.loadThroughRefs(base);
        if (ty == typeck.TY_STR or self.tctx.types.items(.tag)[ty] == .slice or self.tctx.types.items(.tag)[ty] == .array) {
            if (mutable) try self.requireMutablePath(base.ty, ty);
            return self.loadThroughRefs(base);
        }
        switch (self.tctx.types.items(.tag)[ty]) {
            .struct_ty, .enum_ty => {},
            else => return base,
        }
        if (depth == 8) return error.UnsupportedConstruct;
        base = try self.derefIndexBase(base, ty, mutable);
        depth += 1;
    }
    if (mutable and self.tctx.types.items(.tag)[base.ty] == .box_ty)
        try self.requireMutablePath(base.ty, self.tctx.derefType(base.ty));
    return base;
}

pub fn derefIndexBase(self: *FnLowerer, base: Val, ty: TypeId, mutable: bool) anyerror!Val {
    if (mutable) try self.requireMutablePath(base.ty, ty);
    const receiver = try self.loadThroughRefs(base);
    return self.derefPayload(receiver.val, ty, mutable);
}

pub fn lowerIndexReference(self: *FnLowerer, node: NodeIndex, index: NodeIndex, mutable: bool) anyerror!Val {
    const base = try self.lowerExpr(node);
    if (self.recovering and base.ty == typeck.TY_ERROR) return self.poisonVal();
    return self.lowerIndexAddrWithVal(base, try self.lowerExpr(index), mutable);
}

// Keep fat references intact until the caller chooses to borrow, load or store.
pub fn lowerIndexAddrWithVal(self: *FnLowerer, initial: Val, idx: Val, mutable: bool) anyerror!Val {
    if (self.recovering and initial.ty == typeck.TY_ERROR) return self.poisonVal();
    if (self.recovering and idx.ty == typeck.TY_ERROR) return self.poisonVal();
    var indexed = initial;
    const idx_ty = self.tctx.derefAll(idx.ty);
    var depth: usize = 0;
    while (true) : (depth += 1) {
        const ty = self.tctx.derefAll(indexed.ty);
        const tag = self.tctx.types.items(.tag)[ty];
        if (ty == typeck.TY_STR or tag == .slice or tag == .array) {
            if (mutable) try self.requireMutablePath(indexed.ty, ty);
            indexed = try self.loadThroughRefs(indexed);
        }
        if (tag == .map_ty) {
            const ptr = try self.collectionAccess(indexed, idx, .index, null, .{});
            return .{ .kind = .scalar, .val = ptr.val, .ty = try self.tctx.internRef(self.gpa, self.tctx.types.items(.b)[ty], mutable) };
        }
        const nominal = tag == .struct_ty or tag == .enum_ty;
        if (idx.kind == .agg_ptr and !nominal) {
            if (self.tctx.types.items(.tag)[idx.ty] == .range_ty) {
                var view = try self.sliceAccess(indexed, parser.null_node, .{ .range = idx }, .checked);
                if (mutable) view.ty = try self.mutableSliceRef(view.ty);
                return view;
            }
            const start_sym = try self.ws.interner.intern(self.gpa, "start");
            const end_sym = try self.ws.interner.intern(self.gpa, "end");
            if (self.tctx.lookupStructField(idx.ty, start_sym)) |sf| {
                if (self.tctx.lookupStructField(idx.ty, end_sym)) |ef| {
                    const start_v = try self.toScalar(try self.emitLoadTyped(idx.val, sf.offset, sf.ty));
                    const end_v = try self.toScalar(try self.emitLoadTyped(idx.val, ef.offset, ef.ty));
                    return self.lowerSliceWithBounds(indexed, start_v, end_v);
                }
            }
        }
        if (nominal or !self.tctx.isInt(idx_ty)) {
            if (try lookupIndexImpl(self.gpa, self.ws, self.res, self.tctx, ty, idx_ty, mutable)) |item| {
                if (mutable) try self.requireMutablePath(indexed.ty, ty);
                const ast_file = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[item]];
                const info = ast_file.implInfo(self.res.items.items(.impl_node)[item]);
                var recv = indexed;
                var owner = ty;
                if (ast_file.nodes.items(.tag)[info.self_ty] == .ty_slice) {
                    recv = try self.coerceToByteSlice(indexed);
                    const elem = self.tctx.sliceElemType(recv.ty) orelse return error.UnsupportedConstruct;
                    owner = try self.tctx.internSlice(self.gpa, elem);
                    recv.ty = try self.tctx.internRef(self.gpa, owner, mutable);
                }
                const callee = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, owner, @splat(typeck.TY_ERROR));
                return self.emitPreEvaluatedCall(callee, recv, &.{try self.loadThroughRefs(idx)});
            }
        }
        if (!nominal) break;
        if (depth == 8) return error.UnsupportedConstruct;
        indexed = try self.derefIndexBase(indexed, ty, mutable);
    }
    if (idx.kind == .agg_ptr) return error.UnsupportedConstruct;
    if (self.isDeque(indexed.ty)) {
        const i = try self.toScalar(idx);
        try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, i, try self.b.load64(indexed.val, 8)));
        const ref = try self.tctx.internRef(self.gpa, self.bufferElem(indexed.ty), mutable);
        return .{ .kind = .scalar, .val = try self.dequePtr(indexed, i), .ty = ref };
    }
    const base = try self.coerceToByteSlice(indexed);
    const idx_v = try self.toScalar(idx);
    try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, idx_v, base.len));
    const elem = self.tctx.sliceElemType(base.ty) orelse return error.UnsupportedConstruct;
    const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
    return .{ .kind = .scalar, .val = try self.b.gep(base.val, idx_v, stride), .ty = try self.tctx.internRef(self.gpa, elem, mutable) };
}

pub fn tupleField(self: *FnLowerer, ty: TypeId, idx: u32) ?typeck.FieldLoc {
    if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .tuple or idx >= self.tctx.types.items(.b)[ty]) return null;
    const start = self.tctx.types.items(.a)[ty];
    var offset: u32 = 0;
    for (self.tctx.extra_types.items[start .. start + idx + 1], 0..) |elem, i| {
        const layout = self.tctx.layoutOf(elem);
        offset = std.mem.alignForward(u32, offset, @max(layout.@"align", 1));
        if (i == idx) return .{ .index = idx, .offset = offset, .ty = elem };
        offset += layout.size;
    }
    return null;
}

pub fn applyFieldOffset(self: *FnLowerer, base_in: LvalueAddr, field_tok: u32) !?LvalueAddr {
    const ftag = self.lexed().tokens.items(.tag)[field_tok];
    const ftxt = self.tokSlice(field_tok);
    var cur = base_in;
    cur.ty = self.tctx.resolveType(cur.ty);
    while (isPtrType(self.tctx, cur.ty) or self.tctx.isManuallyDrop(cur.ty)) {
        if (self.tctx.isManuallyDrop(cur.ty)) {
            cur.ty = self.tctx.types.items(.a)[cur.ty];
            continue;
        }
        cur.ptr = try self.b.load64(cur.ptr, 0);
        cur.ty = self.tctx.resolveType(self.tctx.derefType(cur.ty));
    }
    if (self.tctx.isDstRef(cur.ty))
        cur = try self.derefPlace(try self.emitLoadTyped(cur.ptr, 0, cur.ty));
    if (cur.ty < self.tctx.types.len and self.tctx.types.items(.tag)[cur.ty] == .range_ty) {
        const shape = self.tctx.rangeKind(cur.ty);
        if (std.mem.eql(u8, ftxt, "end") and shape.hasEnd()) {
            cur.ptr = try self.b.gep(cur.ptr, try self.b.constU64(self.tctx.rangeStride(cur.ty)), 1);
        } else if (!shape.hasStart() or !std.mem.eql(u8, ftxt, "start")) return null;
        cur.ty = self.tctx.types.items(.a)[cur.ty];
        return cur;
    }
    if (ftag == .int_lit or ftag == .float_lit) {
        var it = std.mem.splitScalar(u8, ftxt, '.');
        while (it.next()) |part| {
            const idx: u32 = @intCast(typeck.parseRustInt(part) orelse return null);
            const floc = self.tupleField(cur.ty, idx) orelse (tuplePatternField(self, cur.ty, idx) catch null) orelse return null;
            if (self.tctx.types.items(.tag)[floc.ty] != .slice) cur.tail_len = null;
            if (floc.offset != 0) {
                const off_v = try self.b.constU64(floc.offset);
                cur.ptr = try self.b.gep(cur.ptr, off_v, 1);
            }
            cur.ty = floc.ty;
        }
        return cur;
    }
    const fsym = try self.ws.interner.intern(self.gpa, ftxt);
    const floc = self.tctx.lookupStructField(cur.ty, fsym) orelse return null;
    if (self.tctx.types.items(.tag)[floc.ty] != .slice) cur.tail_len = null;
    if (floc.offset != 0) {
        const off_v = try self.b.constU64(floc.offset);
        cur.ptr = try self.b.gep(cur.ptr, off_v, 1);
    }
    cur.ty = floc.ty;
    return cur;
}

pub fn lowerAssign(self: *FnLowerer, op_tok: u32, lhs_node: NodeIndex, rhs_node: NodeIndex) anyerror!Val {
    const op_tag = self.lexed().tokens.items(.tag)[op_tok];
    return self.assignPlace(op_tag, lhs_node, .{ .expr = rhs_node });
}

pub const AssignSource = union(enum) {
    expr: NodeIndex,
    value: Val,

    pub fn resolve(source: AssignSource, fl: *FnLowerer, hint: TypeId) anyerror!Val {
        return switch (source) {
            .expr => |node| fl.lowerExprWithHint(node, hint),
            .value => |v| v,
        };
    }
};

pub fn tryAppendText(self: *FnLowerer, ptr: ValueId, ty: TypeId, rhs: Val) !?Val {
    const tag = self.tctx.types.items(.tag)[ty];
    if (tag != .string_ty and tag != .cow_ty) return null;
    // Cow's AddAssign<&str> fixes its target to str, including when a
    // generic container supplied a conflicting element hint.
    const text_ty = if (tag == .cow_ty) blk: {
        if (self.tctx.types.items(.a)[ty] != typeck.TY_STR and self.tctx.derefAll(rhs.ty) != typeck.TY_STR)
            return error.UnsupportedConstruct;
        break :blk try self.tctx.internCow(self.gpa, typeck.TY_STR);
    } else ty;
    const target = Val{ .kind = .agg_ptr, .ty = text_ty, .val = ptr };
    const string = if (tag == .cow_ty) try self.cowOwned(target, text_ty, true) else target;
    try self.extendVec(string, rhs);
    return Val{ .kind = .void_val, .ty = typeck.TY_VOID };
}

fn lowerStructAddAssign(self: *FnLowerer, ptr: ValueId, ty: TypeId, rhs_val: Val) anyerror!Val {
    const owner = self.tctx.structNameSym(ty) orelse return error.UnsupportedConstruct;
    const method = try self.ws.interner.intern(self.gpa, "add_assign");
    const rhs_tag = self.tctx.types.items(.tag)[rhs_val.ty];
    const rhs_is_ref = rhs_tag == .ref_imm or rhs_tag == .ref_mut;
    var selected: ?ItemId = null;
    const owner_item = FnLowerer.receiverItem(self.tctx, ty);
    if (owner_item != NONE) {
        if (self.res.item_trait_methods.get(.{ .owner = owner_item, .name = method })) |head| {
            var cur: ?ItemId = head;
            while (cur) |cand| : (cur = self.res.next_method.get(cand)) {
                const c_ast = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[cand]];
                const c_params = c_ast.fnInfo(self.res.items.items(.ast_node)[cand]).params;
                if (c_params.len < 2) continue;
                const p_ty_node = c_ast.nodes.items(.rhs)[c_params[1]];
                const p_is_ref = p_ty_node != parser.null_node and c_ast.nodes.items(.tag)[p_ty_node] == .ty_ref;
                if (p_is_ref == rhs_is_ref) {
                    selected = cand;
                    break;
                }
            }
        }
    }
    const item = selected orelse self.lookupReceiverMethod(ty, owner, method) orelse return error.UnsupportedConstruct;
    const target = Val{ .kind = .agg_ptr, .ty = ty, .val = ptr };
    const callee_id = try root.ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
    return self.emitPreEvaluatedCall(callee_id, target, &.{rhs_val});
}

pub fn assignPlace(self: *FnLowerer, op_tag: lexer.TokenTag, lhs_node: NodeIndex, source: AssignSource) anyerror!Val {
    const a = self.ast();
    const ltag = a.nodes.items(.tag)[lhs_node];
    if (ltag == .expr_paren) return self.assignPlace(op_tag, a.nodes.items(.lhs)[lhs_node], source);
    if (ltag == .expr_tuple) {
        if (op_tag != .eq) return error.UnsupportedConstruct;
        const targets = a.extra_data.items[a.nodes.items(.lhs)[lhs_node]..a.nodes.items(.rhs)[lhs_node]];
        const tuple = try source.resolve(self, typeck.TY_ERROR);
        if (self.recovering and tuple.ty == typeck.TY_ERROR) return self.poisonVal();
        if (self.isTerminated() or (targets.len == 0 and tuple.ty == typeck.TY_VOID))
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        if (tuple.kind != .agg_ptr or self.tctx.types.items(.tag)[tuple.ty] != .tuple or
            self.tctx.types.items(.b)[tuple.ty] != targets.len) return error.UnsupportedConstruct;

        // Tuple literals already own a fresh slot. Snapshot borrowed storage
        // once at the root so earlier writes cannot change later fields.
        var slot = tuple.val;
        if (source == .expr and a.nodes.items(.tag)[source.expr] != .expr_tuple) {
            const layout = self.tctx.layoutOf(tuple.ty);
            slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.emitCopyBytes(slot, tuple.val, layout.size);
        }
        for (targets, 0..) |target, i| {
            const field = self.tupleField(tuple.ty, @intCast(i)) orelse return error.UnsupportedConstruct;
            const value = try self.emitLoadTyped(slot, field.offset, field.ty);
            _ = try self.assignPlace(.eq, target, .{ .value = value });
        }
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    // Case 1: Local variable assignment (`x = ...`, `x += ...`).
    if (ltag == .expr_path) {
        const segs = self.collectPathSegments(a.nodes.items(.lhs)[lhs_node], a.nodes.items(.rhs)[lhs_node]);
        if (segs.len == 1) {
            const name = self.tokSlice(segs.toks[0]);
            if (op_tag == .eq and std.mem.eql(u8, name, "_")) {
                _ = try source.resolve(self, typeck.TY_ERROR);
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            const sym = try self.ws.interner.intern(self.gpa, name);
            const loc_idx: ?usize = blk: {
                var li = self.locals.items.len;
                while (li > 0) {
                    li -= 1;
                    if (self.locals.items[li].name == sym) break :blk li;
                }
                break :blk null;
            };
            if (loc_idx) |li| {
                var loc = self.locals.items[li];
                // Plain assignment establishes an unannotated local's type.
                // Only compound operators need a valid previous value.
                if (self.recovering and loc.ty == typeck.TY_ERROR and op_tag != .eq) return self.poisonVal();
                if (op_tag != .eq) {
                    if (self.tctx.wrappingInner(loc.ty)) |inner|
                        return self.assignWrapping(op_tag, loc.slot_a, inner, try source.resolve(self, wrappingRhsHint(op_tag, loc.ty)));
                }
                const operand = try source.resolve(self, loc.ty);
                const rhs = if (op_tag != .eq and self.tctx.isInt(loc.ty)) try integerOperand(self, operand) else operand;
                if (self.recovering and rhs.ty == typeck.TY_ERROR) return self.poisonVal();
                if (op_tag == .eq and loc.ty == typeck.TY_ERROR and rhs.ty != typeck.TY_ERROR and rhs.kind != .void_val) {
                    const needs_slot = self.slot_locals.contains(sym) or self.tctx.types.items(.tag)[rhs.ty] == .box_ty;
                    loc.ty = rhs.ty;
                    switch (rhs.kind) {
                        .agg_ptr => {
                            const layout = self.tctx.layoutOf(rhs.ty);
                            loc.kind = .agg_slot;
                            loc.slot_a = try self.emitEntryAlloca(@max(layout.size, 1), @max(layout.@"align", 1));
                        },
                        .slice, .dyn_obj, .int128 => {
                            loc.kind = pairLocal(self.tctx, rhs.ty, needs_slot);
                            if (needs_slot) {
                                loc.slot_a = try self.emitEntryAlloca(16, 8);
                            } else {
                                loc.slot_a = self.allocVarId();
                                loc.slot_b = self.allocVarId();
                            }
                        },
                        .scalar => {
                            loc.kind = if (needs_slot) .scalar_slot else .scalar_var;
                            loc.slot_a = if (needs_slot) try self.emitEntryAlloca(8, 8) else self.allocVarId();
                        },
                        .void_val => {},
                    }
                    self.locals.items[li] = loc;
                }
                if (op_tag == .eq and loc.kind == .agg_slot and rhs.kind == .agg_ptr and self.tctx.types.items(.tag)[loc.ty] == .option_ty) {
                    try self.refineAggregate(loc.slot_a, &loc.ty, rhs.ty);
                    self.locals.items[li].ty = loc.ty;
                }
                if (op_tag == .plus_eq and loc.kind == .agg_slot) {
                    if (try self.tryAppendText(loc.slot_a, loc.ty, rhs)) |result| return result;
                    if (self.tctx.types.items(.tag)[loc.ty] == .struct_ty)
                        return lowerStructAddAssign(self, loc.slot_a, loc.ty, rhs);
                }
                if (op_tag == .eq and loc.kind == .agg_slot and
                    self.tctx.types.items(.tag)[loc.ty] == .vec_ty and self.refinesVecElem(loc.ty, rhs.ty))
                    _ = try self.inferVecReceiver(lhs_node, try self.readLocal(loc), self.bufferElem(rhs.ty));
                const rv = if (op_tag != .eq and self.tctx.isInt128(loc.ty))
                    try self.wideBinary(op_tag, try self.readLocal(loc), rhs)
                else
                    try self.coercePair(rhs, loc.ty);
                switch (loc.kind) {
                    .scalar_var => {
                        const new_val = if (op_tag == .eq)
                            try self.toScalar(rv)
                        else blk: {
                            const old_v = try self.b.readVar(loc.slot_a, self.b.current_block);
                            break :blk try self.applyCompoundOp(op_tag, loc.ty, old_v, try self.toScalar(rv));
                        };
                        try self.b.writeVar(loc.slot_a, self.b.current_block, new_val);
                        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    },
                    .scalar_slot => {
                        const new_val = if (op_tag == .eq)
                            try self.toScalar(rv)
                        else blk: {
                            const old_v = try self.b.load64(loc.slot_a, 0);
                            break :blk try self.applyCompoundOp(op_tag, loc.ty, old_v, try self.toScalar(rv));
                        };
                        try self.b.store64(loc.slot_a, new_val, 0);
                        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    },
                    .slice_var, .dyn_var, .int128_var => {
                        try self.b.writeVar(loc.slot_a, self.b.current_block, rv.val);
                        try self.b.writeVar(loc.slot_b, self.b.current_block, rv.len);
                        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    },
                    .slice_slot, .dyn_slot, .int128_slot => {
                        try self.b.store64(loc.slot_a, rv.val, 0);
                        try self.b.store64(loc.slot_a, rv.len, 8);
                        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    },
                    .agg_slot => {
                        try self.emitStoreTyped(loc.slot_a, 0, loc.ty, rv);
                        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                    },
                }
            }
        }
    }

    // Case 2: Memory lvalue (`self.start = ...`, `(self.0).0[i] |= ...`, `arr[i] = ...`, `*p = ...`).
    if (try self.lowerPlaceAddr(lhs_node, .mutable)) |lv| {
        if (self.recovering and lv.ty == typeck.TY_ERROR) return self.poisonVal();
        if (op_tag != .eq) {
            if (self.tctx.wrappingInner(lv.ty)) |inner|
                return self.assignWrapping(op_tag, lv.ptr, inner, try source.resolve(self, wrappingRhsHint(op_tag, lv.ty)));
        }
        if (op_tag == .plus_eq and source == .expr and self.tctx.types.items(.tag)[lv.ty] == .struct_ty) {
            const rhs_val = try self.lowerExpr(source.expr);
            if (self.recovering and rhs_val.ty == typeck.TY_ERROR) return self.poisonVal();
            return lowerStructAddAssign(self, lv.ptr, lv.ty, rhs_val);
        }
        const operand = try source.resolve(self, lv.ty);
        const rv = if (op_tag != .eq and self.tctx.isInt(lv.ty)) try integerOperand(self, operand) else operand;
        if (self.recovering and rv.ty == typeck.TY_ERROR) return self.poisonVal();
        if (op_tag == .plus_eq) {
            if (try self.tryAppendText(lv.ptr, lv.ty, rv)) |result| return result;
        }
        if (op_tag == .eq) {
            try self.emitStoreTyped(lv.ptr, 0, lv.ty, rv);
        } else {
            const old_val = try self.emitLoadTyped(lv.ptr, 0, lv.ty);
            if (self.tctx.isInt128(lv.ty)) {
                try self.emitStoreTyped(lv.ptr, 0, lv.ty, try self.wideBinary(op_tag, old_val, rv));
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            const updated = try self.applyCompoundOp(op_tag, lv.ty, try self.toScalar(old_val), try self.toScalar(rv));
            try self.emitStoreTyped(lv.ptr, 0, lv.ty, .{ .kind = .scalar, .ty = lv.ty, .val = updated });
        }
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    return error.UnsupportedConstruct;
}

pub fn applyCompoundOp(self: *FnLowerer, op_tag: lexer.TokenTag, ty: TypeId, old_v: ValueId, rhs_v: ValueId) !ValueId {
    if (self.tctx.isFloat(ty)) {
        return switch (op_tag) {
            .plus_eq => self.b.fadd(old_v, rhs_v),
            .minus_eq => self.b.fsub(old_v, rhs_v),
            .star_eq => self.b.fmul(old_v, rhs_v),
            .slash_eq => self.b.fdiv(old_v, rhs_v),
            else => rhs_v,
        };
    }
    return (try self.integerBinary(op_tag, ty, old_v, rhs_v)).val;
}

pub fn wildcardPointerMutability(a: *const parser.Ast, lex: *const lexer.LexResult, node: NodeIndex) ?bool {
    if (node == parser.null_node) return null;
    const ptr = a.nodes.get(node);
    if (ptr.tag != .ty_ptr or ptr.lhs == parser.null_node or a.nodes.items(.tag)[ptr.lhs] != .ty_infer) return null;
    return lex.tokens.items(.tag)[ptr.main_tok + 1] == .kw_mut;
}

pub fn inferPointerCast(self: *FnLowerer, source: TypeId, is_mut: bool) Allocator.Error!TypeId {
    // Preserve the entire unsized pointee, including slice and str metadata.
    const inner = if (isRawPointer(self.tctx, source))
        self.tctx.derefType(source)
    else
        try self.referencePointee(source) orelse return typeck.TY_ERROR;
    return self.tctx.internPtr(self.gpa, inner, is_mut);
}

pub fn lowerCast(self: *FnLowerer, expr_node: NodeIndex, ty_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    if (wildcardPointerMutability(self.ast(), self.lexed(), ty_node)) |is_mut| {
        const v = try self.lowerExpr(expr_node);
        if (self.recovering and v.ty == typeck.TY_ERROR) return self.poisonVal();
        const inferred = try self.inferPointerCast(v.ty, is_mut);
        const target = if (inferred != typeck.TY_ERROR)
            inferred
        else if (isRawPointer(self.tctx, hint_ty))
            try self.tctx.internPtr(self.gpa, self.tctx.derefType(hint_ty), is_mut)
        else
            try resolveLowerTypeInAst(self.ast(), self.gpa, self.ws, self.res, self.tctx, self.file_id, ty_node, &self.localSubst());
        return self.castValue(v, target);
    }
    const target_ty = if (self.ast().nodes.items(.tag)[ty_node] == .ty_infer and hint_ty != typeck.TY_ERROR)
        hint_ty
    else
        try resolveLowerTypeInAst(self.ast(), self.gpa, self.ws, self.res, self.tctx, self.file_id, ty_node, &self.localSubst());
    return self.castValue(try self.lowerExprWithHint(expr_node, target_ty), target_ty);
}

pub fn castValue(self: *FnLowerer, v: Val, target_ty: TypeId) anyerror!Val {
    if (self.recovering and v.ty == typeck.TY_ERROR) return self.poisonVal();
    if (self.tctx.isFatDyn(target_ty)) return self.coercePair(v, target_ty);
    // Raw casts between slice-tailed pointers preserve the metadata word
    // verbatim, even when the nominal pointee or element stride changes.
    if (isRawPointer(self.tctx, target_ty) and
        (self.tctx.isFatSlice(target_ty) or self.tctx.isDstRef(target_ty)))
    {
        if (v.kind == .slice and (self.tctx.isFatSlice(v.ty) or self.tctx.isDstRef(v.ty)))
            return .{ .kind = .slice, .ty = target_ty, .val = v.val, .len = v.len };
        if (self.tctx.isDstRef(target_ty)) return error.UnsupportedConstruct;
    }
    // Unsizing an array reference retains the element count in the second word.
    if (self.tctx.isFatSlice(target_ty)) {
        var view = try self.coercePair(v, target_ty);
        if (view.kind != .slice) return error.UnsupportedConstruct;
        view.ty = target_ty;
        return view;
    }
    return self.convertPrimitive(v, target_ty);
}

// Normalize both limbs, then round once at the destination precision.
// Going through a rounded f64 first can change halfway cases for f32.
fn wideFloat(self: *FnLowerer, v: Val, target: TypeId) !Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const sign = if (self.tctx.isSigned(v.ty)) try b.cmp(.cmp_lt, v.len, zero) else zero;
    const mag = try self.select128(sign, try self.negate128(v), v);
    const small = try b.cmp(.cmp_eq, mag.len, zero);
    var hi = try b.select(.u64, small, mag.val, mag.len);
    var lo = try b.select(.u64, small, zero, mag.val);
    var exponent = try b.select(.u64, small, try b.constU64(1085), try b.constU64(1149));
    inline for (.{ 32, 16, 8, 4, 2, 1 }) |n| {
        const shift = try b.constU64(n);
        const carry = try b.lsr(lo, try b.constU64(64 - n));
        const move = try b.cmp(.cmp_ult, hi, try b.constU64(1 << (64 - n)));
        hi = try b.select(.u64, move, try b.bitOr(try b.shl(hi, shift), carry), hi);
        lo = try b.select(.u64, move, try b.shl(lo, shift), lo);
        exponent = try b.sub(exponent, try b.select(.u64, move, shift, zero));
    }
    const discard: u6 = if (target == typeck.TY_F32) 40 else 11;
    const kept = try b.lsr(hi, try b.constU64(discard));
    const guard = try b.lsr(hi, try b.constU64(discard - 1));
    const tail = try b.bitOr(lo, try b.bitAnd(hi, try b.constU64((@as(u64, 1) << (discard - 1)) - 1)));
    const up = try b.bitAnd(try b.bitAnd(guard, one), try b.bitOr(kept, try b.cmp(.cmp_ne, tail, zero)));
    // The leading significand bit supplies the last unit of the exponent.
    const rounded = try b.shl(try b.add(kept, up), try b.constU64(discard - 11));
    const magnitude = try b.add(try b.shl(exponent, try b.constU64(52)), rounded);
    const signed_bits = try b.bitOr(magnitude, try b.shl(sign, try b.constU64(63)));
    const bits = try b.select(.u64, try b.cmp(.cmp_ne, hi, zero), signed_bits, zero);
    return .{ .kind = .scalar, .ty = target, .val = if (target == typeck.TY_F32) try self.expandF32(try self.packF32(bits)) else bits };
}

pub fn convertPrimitive(self: *FnLowerer, source: Val, target_ty: TypeId) !Val {
    if (source.kind == .int128 and self.tctx.isFloat(target_ty)) return wideFloat(self, source, target_ty);
    var v = source;
    if (self.tctx.isInt(target_ty) and v.ty < self.tctx.types.len) {
        const tags = self.tctx.types.items(.tag);
        const by_ref = tags[v.ty] == .ref_imm or tags[v.ty] == .ref_mut;
        const ty = if (by_ref) self.tctx.derefType(v.ty) else v.ty;
        if (ty < tags.len and tags[ty] == .enum_ty) {
            // Unit enums can be narrower than the tag stored in a payload enum.
            if (by_ref or v.kind == .agg_ptr) v = try self.emitLoadTyped(v.val, 0, ty);
            if (v.kind == .agg_ptr)
                v = .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.load64(v.val, 0) };
        }
    }
    const raw = try self.toScalar(v);
    const sv = try self.signExtendFromType(raw, v.ty);
    if (self.tctx.isFloat(target_ty)) {
        const fv = if (self.tctx.isFloat(v.ty)) sv else if (self.tctx.isSigned(v.ty)) try self.b.i64ToF64(sv) else try self.b.u64ToF64(sv);
        const rounded = if (target_ty == typeck.TY_F32) try self.expandF32(try self.packF32(fv)) else fv;
        return .{ .kind = .scalar, .ty = target_ty, .val = rounded };
    }
    if (self.tctx.isFloat(v.ty)) {
        const iv = if (self.tctx.isSigned(target_ty)) try self.b.f64ToI64(sv) else try self.b.f64ToU64(sv);
        return .{ .kind = .scalar, .ty = target_ty, .val = iv };
    }
    if (self.tctx.isInt128(target_ty)) {
        var normalized = v;
        normalized.val = sv;
        return self.widen(normalized, target_ty);
    }
    const result = if (target_ty == typeck.TY_BOOL)
        try self.b.cmp(.cmp_ne, sv, try self.b.constU64(0))
    else if (self.tctx.isSigned(target_ty))
        try self.signExtendFromType(sv, target_ty)
    else
        try self.maskToWidth(sv, target_ty);
    return .{ .kind = .scalar, .ty = target_ty, .val = result };
}

pub fn tryFromInteger(self: *FnLowerer, v: Val, target_ty: TypeId) !Val {
    // A conversion fits iff extending both values to 128 bits preserves
    // every bit and a signed/unsigned change preserves the sign.
    const source_bits = try self.convertPrimitive(v, typeck.TY_U128);
    const converted = try self.convertPrimitive(v, target_ty);
    const dst = try self.widen(converted, typeck.TY_U128);
    const lo_diff = try self.b.bitXor(source_bits.val, dst.val);
    const hi_diff = try self.b.bitXor(source_bits.len, dst.len);
    var diff = try self.b.bitOr(lo_diff, hi_diff);
    if (self.tctx.isSigned(v.ty) != self.tctx.isSigned(target_ty)) {
        diff = try self.b.bitOr(diff, try self.b.lsr(source_bits.len, try self.b.constU64(63)));
    }
    const failed = try self.b.cmp(.cmp_ne, diff, try self.b.constU64(0));
    const result_ty = try self.tctx.internResult(self.gpa, target_ty, typeck.TY_I64);
    const layout = self.tctx.layoutOf(result_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    try self.b.store64(slot, failed, 0);
    try self.b.store64(slot, try self.b.select(.u64, failed, try self.b.constU64(1), dst.val), 8);
    if (self.tctx.isInt128(target_ty)) try self.b.store64(slot, dst.len, 16);
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
}

pub fn lowerFieldExpr(self: *FnLowerer, field_tok: u32, recv_node: NodeIndex) anyerror!Val {
    const base_lv: LvalueAddr = (try self.lowerPlaceAddr(recv_node, .shared)) orelse blk: {
        const rv = try self.lowerExpr(recv_node);
        if (self.recovering and rv.ty == typeck.TY_ERROR) return self.poisonVal();
        if (self.tctx.isDstRef(rv.ty)) break :blk try self.derefPlace(rv);
        break :blk LvalueAddr{ .ptr = try self.toScalar(rv), .ty = self.tctx.derefType(rv.ty) };
    };
    // Only reads may follow Deref here. Writes require a DerefMut projection.
    var base = base_lv;
    if (self.recovering and base_lv.ty == typeck.TY_ERROR) return self.poisonVal();
    var seen: [64]TypeId = undefined;
    var depth: usize = 0;
    while (true) {
        if (try self.applyFieldOffset(base, field_tok)) |target| {
            if (target.tail_len != null) return self.borrowUnsizedPlace(target, false);
            return self.emitLoadTyped(target.ptr, 0, target.ty);
        }
        while (isPtrType(self.tctx, base.ty)) {
            base.ptr = try self.b.load64(base.ptr, 0);
            base.ty = self.tctx.derefType(base.ty);
        }
        if (depth == seen.len or std.mem.indexOfScalar(TypeId, seen[0..depth], base.ty) != null)
            return error.UnsupportedConstruct;
        seen[depth] = base.ty;
        depth += 1;
        const owner = self.tctx.structNameSym(base.ty) orelse return error.UnsupportedConstruct;
        const method = self.lookupReceiverMethod(base.ty, owner, try self.ws.interner.intern(self.gpa, "deref")) orelse return error.UnsupportedConstruct;
        if (self.res.items.items(.trait_name)[method] != try self.ws.interner.intern(self.gpa, "Deref"))
            return error.UnsupportedConstruct;
        const recv = Val{ .kind = .agg_ptr, .ty = base.ty, .val = base.ptr };
        const projected = try self.emitGenericItemCall(method, base.ty, recv, &.{}, null, typeck.TY_ERROR);
        if (self.tctx.types.items(.tag)[projected.ty] != .ref_imm) return error.UnsupportedConstruct;
        base = .{ .ptr = try self.toScalar(projected), .ty = self.tctx.derefType(projected.ty) };
    }
}

pub fn lowerIndexExpr(self: *FnLowerer, base_node: NodeIndex, idx_node: NodeIndex) anyerror!Val {
    if (self.ast().nodes.items(.tag)[idx_node] == .expr_range) return self.lowerSliceRange(base_node, idx_node);
    const reference = try self.lowerIndexReference(base_node, idx_node, false);
    if (self.recovering and reference.ty == typeck.TY_ERROR) return self.poisonVal();
    if (reference.kind == .slice) return reference;
    return self.emitLoadTyped(reference.val, 0, self.tctx.derefType(reference.ty));
}

// A unit variant has a constant image even if siblings carry payloads.
fn appendUnitVariant(self: *FnLowerer, node: NodeIndex, ty: TypeId, image: *std.ArrayList(u8)) !bool {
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
            const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[node]));
            break :blk try self.readLocal(self.lookupLocal(sym) orelse {
                self.noteError("UnknownVariable", self.ws.interner.get(sym), node, "unknown variable");
                return error.UnknownVariable;
            });
        };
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
    for (fields, values) |field, value|
        try self.emitStoreTyped(ptr, field.offset, if (field.index == tail.index) value.ty else field.ty, value);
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
                    const name = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[field]));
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
                        try self.readLocal(self.lookupLocal(name) orelse {
                            self.noteError("UnknownVariable", self.ws.interner.get(name), field, "unknown variable");
                            return error.UnknownVariable;
                        })
                    else
                        try self.lowerExprWithHint(init, field_ty);
                    if (values[idx].ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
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
                return self.emitEnumVariant(ety, concrete, values);
            }
        }
    }

    const struct_ty: TypeId = if (std.mem.eql(u8, name_str, "Self"))
        self.self_ty
    else blk: {
        const item_id = try self.structLiteralItem(segs) orelse return error.UnsupportedConstruct;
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
        else blk: {
            const loc = self.lookupLocal(fsym) orelse {
                self.noteError("UnknownVariable", self.ws.interner.get(fsym), fnode, "unknown variable");
                return error.UnknownVariable;
            };
            break :blk try self.readLocal(loc);
        };
        try self.emitStoreTyped(slot, floc.offset, floc.ty, fval);
    }

    return .{ .kind = .agg_ptr, .ty = struct_ty, .val = slot };
}

// Keep non-slices (null) distinct from slices whose element must be inferred.
pub fn sliceElemHint(self: *FnLowerer, ty: TypeId) ?TypeId {
    const elem = self.tctx.resolveType(self.tctx.sliceElemType(ty) orelse return null);
    return if (self.tctx.types.items(.tag)[elem] == .type_var) typeck.TY_ERROR else elem;
}

pub fn arrayElemHint(self: *FnLowerer, ty: TypeId) TypeId {
    if (ty == typeck.TY_SLICE_U8) return typeck.TY_U8;
    const base = self.tctx.derefAll(ty);
    const elem = if (base < self.tctx.types.len and
        (self.tctx.types.items(.tag)[base] == .array or self.tctx.types.items(.tag)[base] == .vec_ty))
        self.tctx.resolveType(self.tctx.types.items(.a)[base])
    else
        self.sliceElemHint(base) orelse return typeck.TY_ERROR;
    return switch (self.tctx.types.items(.tag)[elem]) {
        .type_var, .generic_param => typeck.TY_ERROR,
        else => elem,
    };
}

pub fn lowerArrayLit(self: *FnLowerer, span_s: u32, span_e: u32, hint_ty: TypeId) anyerror!Val {
    const elems = self.ast().extra_data.items[span_s..span_e];
    var elem_ty = self.arrayElemHint(hint_ty);
    if (elems.len == 0) {
        const array = try self.tctx.internArray(self.gpa, elem_ty, 0);
        const alignment = if (elem_ty == typeck.TY_ERROR) 1 else self.tctx.layoutOf(elem_ty).@"align";
        return .{ .kind = .agg_ptr, .ty = array, .val = try self.b.constU64(alignment) };
    }
    var has_hint = elem_ty != typeck.TY_ERROR;
    if (!has_hint) elem_ty = typeck.TY_U64;
    if (!has_hint and elems.len > 1) {
        const a = self.ast();
        const ntags = a.nodes.items(.tag);
        const nlhss = a.nodes.items(.lhs);
        const nrhss = a.nodes.items(.rhs);
        const nmains = a.nodes.items(.main_tok);
        for (elems) |en| {
            if (ntags[en] == .expr_path and nrhss[en] == nlhss[en] + 1) {
                if (self.ws.interner.lookup(self.tokSlice(nlhss[en]))) |sym| {
                    if (self.lookupLocal(sym)) |loc| {
                        if (loc.ty != typeck.TY_ERROR) {
                            elem_ty = loc.ty;
                            has_hint = true;
                            break;
                        }
                    } else if (self.subst.lookupConst(sym) == null) {
                        const item = self.lookupScopedConst(sym) orelse continue;
                        const row = self.res.items.get(item);
                        if (row.kind != .const_def) continue;
                        const annotation = self.ws.files.items(.ast)[row.file_id].nodes.items(.lhs)[row.ast_node];
                        const ty = try self.resolveTypeNodeIn(row, annotation);
                        if (!self.tctx.isInt(ty)) continue;
                        elem_ty = ty;
                        has_hint = true;
                        break;
                    }
                }
            } else if (ntags[en] == .expr_literal) {
                const lt = self.lexed().tokens.items(.tag)[nmains[en]];
                if (lt == .byte_lit) {
                    elem_ty = typeck.TY_U8;
                    has_hint = true;
                    break;
                } else if (lt == .int_lit) {
                    // An unsuffixed literal can take its type from a later element.
                    if (intLiteralSuffix(self.tokSlice(nmains[en]))) |it| {
                        elem_ty = it;
                        has_hint = true;
                        break;
                    }
                }
            }
        }
    }
    var lowered_vals: std.ArrayListUnmanaged(Val) = .empty;
    defer lowered_vals.deinit(self.gpa);
    try lowered_vals.ensureTotalCapacity(self.gpa, elems.len);
    // A leading None carries no payload type. Defer these pure constructors
    // until a later element determines both the payload and the array stride.
    var deferred: usize = 0;
    if (!has_hint) {
        const a = self.ast();
        for (elems[0 .. elems.len - 1]) |en| {
            if (a.nodes.items(.tag)[en] != .expr_path) break;
            const start = a.nodes.items(.lhs)[en];
            if (a.nodes.items(.rhs)[en] != start + 1 or !std.mem.eql(u8, self.tokSlice(start), "None")) break;
            deferred += 1;
        }
    }
    for (elems[deferred..], 0..) |en, i| {
        const v = try self.lowerExprWithHint(en, if (has_hint) elem_ty else typeck.TY_ERROR);
        // A loop pattern may constrain only some fields. Use the first
        // completed tuple for the stride and for subsequent elements.
        const partial_tuple = i == 0 and has_hint and elem_ty < self.tctx.types.len and
            self.tctx.types.items(.tag)[elem_ty] == .tuple and blk: {
            const start = self.tctx.types.items(.a)[elem_ty];
            const count = self.tctx.types.items(.b)[elem_ty];
            break :blk std.mem.indexOfScalar(TypeId, self.tctx.extra_types.items[start..][0..count], typeck.TY_ERROR) != null;
        };
        // A loop-body inference hint cannot change an existing struct's layout.
        const concrete_struct = v.ty < self.tctx.types.len and self.tctx.types.items(.tag)[v.ty] == .struct_ty and
            self.ast().nodes.items(.tag)[en] == .expr_path;
        if (i == 0 and (!has_hint or partial_tuple or concrete_struct) and v.ty != typeck.TY_ERROR) {
            elem_ty = v.ty;
            has_hint = true;
        }
        if (i == 0) {
            for (elems[0..deferred]) |none| lowered_vals.appendAssumeCapacity(try self.lowerExprWithHint(none, elem_ty));
        }
        lowered_vals.appendAssumeCapacity(v);
    }
    const elem_l = self.tctx.layoutOf(elem_ty);
    const stride = @max(@as(u32, 1), (elem_l.size +| (@max(elem_l.@"align", 1) - 1)) & ~(@max(elem_l.@"align", 1) - 1));
    const total = std.math.mul(u32, stride, @intCast(elems.len)) catch return error.UnsupportedConstruct;
    const slot = try self.emitEntryAlloca(@max(total, 8), @max(elem_l.@"align", 8));
    for (lowered_vals.items, 0..) |v, i| {
        try self.emitStoreTyped(slot, @intCast(i * stride), elem_ty, v);
    }
    const arr_ty = try self.tctx.internArray(self.gpa, elem_ty, @intCast(elems.len));
    return .{ .kind = .agg_ptr, .ty = arr_ty, .val = slot };
}

/// Lower the callable once inside the loop, even when its result determines
/// the array layout. Entry allocations dominate the loop and its exit.
pub fn lowerArrayTransform(self: *FnLowerer, source: ?Val, callable: NodeIndex, hint_ty: TypeId) anyerror!Val {
    var expected = hint_ty;
    if (source == null and (expected >= self.tctx.types.len or self.tctx.types.items(.tag)[expected] != .array)) {
        expected = self.abi.ret_ty;
        if (expected < self.tctx.types.len) {
            const tag = self.tctx.types.items(.tag)[expected];
            if (tag == .result_ty or tag == .option_ty) expected = self.tctx.types.items(.a)[expected];
        }
    }
    const has_array = expected < self.tctx.types.len and self.tctx.types.items(.tag)[expected] == .array;
    if (!has_array and source == null) return error.UnsupportedConstruct;
    const input_ty = if (source) |src_val| self.tctx.derefAll(src_val.ty) else expected;
    const count = self.tctx.types.items(.b)[input_ty];
    if (has_array and self.tctx.types.items(.b)[expected] != count) return error.UnsupportedConstruct;
    const elem_hint = if (has_array) self.tctx.types.items(.a)[expected] else typeck.TY_ERROR;

    if (count <= 8) {
        var slot: ValueId = NONE;
        var elem_ty: TypeId = elem_hint;
        var out_stride: u32 = 0;
        for (0..count) |idx| {
            const arg: Val = if (source) |src_val| blk: {
                const elem = self.tctx.types.items(.a)[input_ty];
                const layout = self.tctx.layoutOf(elem);
                const in_stride = std.mem.alignForward(u32, layout.size, @max(layout.@"align", 1));
                break :blk try self.emitLoadTyped(src_val.val, @intCast(idx * in_stride), elem);
            } else .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(idx) };
            const value = try self.invokeInlineCallable(callable, arg, elem_hint);
            if (idx == 0) {
                elem_ty = if (elem_hint == typeck.TY_ERROR) value.ty else elem_hint;
                if (elem_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
                const out = self.tctx.layoutOf(elem_ty);
                out_stride = std.mem.alignForward(u32, out.size, @max(out.@"align", 1));
                const bytes = std.math.mul(u32, out_stride, count) catch return error.UnsupportedConstruct;
                slot = try self.emitEntryAlloca(@max(bytes, 8), @max(out.@"align", 8));
            }
            if (out_stride != 0) try self.emitStoreTyped(slot, @intCast(idx * out_stride), elem_ty, value);
        }
        if (count == 0) {
            if (elem_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
            slot = try self.emitEntryAlloca(8, 8);
        }
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internArray(self.gpa, elem_ty, count), .val = slot };
    }

    const hdr = try self.b.createBlock();
    const body = try self.b.createBlock();
    const done = try self.b.createBlock();
    const iv = try self.iteratorCounter();
    try self.b.jump(hdr);
    self.b.switchToBlock(hdr);
    const i = try self.b.readVar(iv, hdr);
    try self.b.branch(try self.b.cmp(.cmp_ult, i, try self.b.constU64(count)), body, done);
    self.b.switchToBlock(body);
    try self.b.sealBlock(body);
    const arg: Val = if (source) |src_val| blk: {
        const elem = self.tctx.types.items(.a)[input_ty];
        const layout = self.tctx.layoutOf(elem);
        const stride = std.mem.alignForward(u32, layout.size, @max(layout.@"align", 1));
        const ptr = if (stride == 0) src_val.val else try self.b.gep(src_val.val, i, stride);
        break :blk try self.emitLoadTyped(ptr, 0, elem);
    } else .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = i };
    const value = try self.invokeInlineCallable(callable, arg, elem_hint);
    const elem_ty = if (elem_hint == typeck.TY_ERROR) value.ty else elem_hint;
    if (elem_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
    const out = self.tctx.layoutOf(elem_ty);
    const stride = std.mem.alignForward(u32, out.size, @max(out.@"align", 1));
    const bytes = std.math.mul(u32, stride, count) catch return error.UnsupportedConstruct;
    const slot = try self.emitEntryAlloca(bytes, out.@"align");
    if (stride != 0) try self.emitStoreTyped(try self.b.gep(slot, i, stride), 0, elem_ty, value);
    try self.b.writeVar(iv, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
    try self.b.jump(hdr);
    try self.b.sealBlock(hdr);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internArray(self.gpa, elem_ty, count), .val = slot };
}

pub fn lowerArrayRepeat(self: *FnLowerer, val_node: NodeIndex, count_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    var elem_ty = self.arrayElemHint(hint_ty);
    const raw_count = typeck.evalConstInAst(self.ast(), self.ws, self.res, self.tctx, self.file_id, count_node, &self.subst, 0) orelse
        (typeck.parseRustInt(self.tokSlice(self.ast().nodes.items(.main_tok)[count_node])) orelse 0);
    const count = std.math.cast(u32, raw_count) orelse return error.UnsupportedConstruct;
    const elem_val = try self.lowerExprWithHint(val_node, elem_ty);
    if (elem_ty == typeck.TY_ERROR) {
        elem_ty = if (elem_val.ty != typeck.TY_ERROR) elem_val.ty else typeck.TY_U64;
    }
    const elem_l = self.tctx.layoutOf(elem_ty);
    const stride = @max(@as(u32, 1), (elem_l.size +| (@max(elem_l.@"align", 1) - 1)) & ~(@max(elem_l.@"align", 1) - 1));
    const total_bytes = std.math.mul(u32, stride, count) catch return error.UnsupportedConstruct;
    const slot = try self.emitEntryAlloca(@max(total_bytes, 8), @max(elem_l.@"align", 8));
    if (count <= 16) {
        for (0..count) |i| {
            try self.emitStoreTyped(slot, @intCast(i * stride), elem_ty, elem_val);
        }
    } else {
        const hdr = try self.b.createBlock();
        const body = try self.b.createBlock();
        const done = try self.b.createBlock();
        const iv = self.allocVarId();
        try self.b.writeVar(iv, self.b.current_block, try self.b.constU64(0));
        try self.b.jump(hdr);
        self.b.switchToBlock(hdr);
        const cur = try self.b.readVar(iv, hdr);
        try self.b.branch(try self.b.cmp(.cmp_ult, cur, try self.b.constU64(count)), body, done);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        const dst_p = try self.b.gep(slot, cur, stride);
        try self.emitStoreTyped(dst_p, 0, elem_ty, elem_val);
        try self.b.writeVar(iv, self.b.current_block, try self.b.add(cur, try self.b.constU64(1)));
        try self.b.jump(hdr);
        try self.b.sealBlock(hdr);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
    }
    const arr_ty = try self.tctx.internArray(self.gpa, elem_ty, count);
    return .{ .kind = .agg_ptr, .ty = arr_ty, .val = slot };
}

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

fn receiveError(self: *FnLowerer, ty: TypeId) ?ReceiveError {
    if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .struct_ty) return null;
    const sid = self.tctx.types.items(.a)[ty];
    if (self.tctx.structs.items(.item_id)[sid] != NONE) return null;
    return std.meta.stringToEnum(ReceiveError, self.ws.interner.get(self.tctx.structs.items(.name)[sid]));
}

fn sliceRestIndex(self: *FnLowerer, pats: []const NodeIndex) ?usize {
    for (pats, 0..) |pat, i| {
        if (self.ast().nodes.items(.tag)[pat] == .pat_rest) return i;
    }
    return null;
}

// The parser represents both (p) and (p,) as singleton tuples.
fn groupedPattern(self: *FnLowerer, pat: NodeIndex) ?NodeIndex {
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

fn tuplePatternField(self: *FnLowerer, sty: TypeId, idx: usize) !typeck.FieldLoc {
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
fn addressPattern(self: *FnLowerer, pat: NodeIndex, ty: TypeId) ?bool {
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
    const owner = @import("stdlib.zig").netOwner(self, base);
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

const PatternPayload = union(enum) {
    field: TypeId,
    borrowed: TypeId,
    v4,
    v6,

    fn load(payload: PatternPayload, self: *FnLowerer, raw: ValueId) !Val {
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
            if (@import("stdlib.zig").netOwner(self, sty) == .IpAddr and inner_pats.len == 1) {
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

/// Binds all variables in `pat_node` against `val` (including `ref byte`, `&b`, `Some(x)`, `Ok(x)`, `Err(e)`, struct & enum payloads).
pub fn bindPattern(self: *FnLowerer, pat_node: NodeIndex, val: Val, declared_ty: TypeId) anyerror!void {
    if (pat_node == parser.null_node) return;
    const a = self.ast();
    const ptag = a.nodes.items(.tag)[pat_node];
    const lhs = a.nodes.items(.lhs)[pat_node];
    const rhs = a.nodes.items(.rhs)[pat_node];
    const main_tok = a.nodes.items(.main_tok)[pat_node];
    if (self.recovering and val.ty == typeck.TY_ERROR) {
        switch (ptag) {
            .pat_ident => {
                const name = try self.ws.interner.intern(self.gpa, self.tokSlice(main_tok));
                try self.bindVal(name, val, typeck.TY_ERROR);
                if (lhs != parser.null_node) try self.bindPattern(lhs, val, typeck.TY_ERROR);
            },
            .pat_path => if (self.patHasBindings(pat_node)) {
                try self.bindVal(try self.ws.interner.intern(self.gpa, self.tokSlice(rhs - 1)), val, typeck.TY_ERROR);
            },
            .pat_ref, .pat_field, .pat_or => try self.bindPattern(lhs, val, typeck.TY_ERROR),
            .pat_tuple, .pat_struct, .pat_tuple_struct, .pat_slice => for (a.extra_data.items[lhs..rhs]) |sub| try self.bindPattern(sub, val, typeck.TY_ERROR),
            else => {},
        }
        return;
    }

    const sty = self.tctx.resolveType(self.tctx.derefAll(self.tctx.resolveType(val.ty)));
    const sty_tag = if (sty < self.tctx.types.len) self.tctx.types.items(.tag)[sty] else typeck.TypeTag.prim;

    switch (ptag) {
        .pat_wild, .pat_lit, .pat_range, .pat_rest => {},
        .pat_or => {
            // If an or-pattern carries bindings (e.g. `A(x) | B(x)`), check if the first alternative matches
            // and bind from whichever alternative matched; for binding-free or-patterns (`4 | 11 | 13`), no-op.
            if (self.patHasBindings(lhs)) {
                const left_cond = try self.emitPatCondition(lhs, val);
                if (left_cond) |lc| {
                    const l_blk = try self.b.createBlock();
                    const r_blk = try self.b.createBlock();
                    const m_blk = try self.b.createBlock();
                    try self.b.branch(lc, l_blk, r_blk);
                    const saved = self.locals.items.len;
                    self.b.switchToBlock(l_blk);
                    try self.b.sealBlock(l_blk);
                    try self.bindPattern(lhs, val, declared_ty);
                    const l_added = self.locals.items[saved..];
                    // Both paths must initialize the same bindings. In particular,
                    // Box values live in entry slots, even when never borrowed.
                    const shared_vars = try self.gpa.dupe(LocalBinding, l_added);
                    defer self.gpa.free(shared_vars);
                    try self.b.jump(m_blk);
                    self.locals.shrinkRetainingCapacity(saved);
                    self.b.switchToBlock(r_blk);
                    try self.b.sealBlock(r_blk);
                    try self.bindPattern(rhs, val, declared_ty);
                    for (shared_vars) |loc| {
                        const index = self.localIndex(loc.name) orelse return error.UnsupportedConstruct;
                        if (index < saved) return error.UnsupportedConstruct;
                        const right = self.locals.items[index];
                        if (right.ty != loc.ty) return error.UnsupportedConstruct;
                        const rv = try self.readLocal(right);
                        switch (loc.kind) {
                            .scalar_var => try self.b.writeVar(loc.slot_a, self.b.current_block, rv.val),
                            .slice_var, .dyn_var, .int128_var => {
                                try self.b.writeVar(loc.slot_a, self.b.current_block, rv.val);
                                try self.b.writeVar(loc.slot_b, self.b.current_block, rv.len);
                            },
                            .scalar_slot => try self.b.store64(loc.slot_a, rv.val, 0),
                            .slice_slot, .dyn_slot, .int128_slot, .agg_slot => try self.emitStoreTyped(loc.slot_a, 0, loc.ty, rv),
                        }
                    }
                    try self.b.jump(m_blk);
                    self.locals.shrinkRetainingCapacity(saved);
                    self.b.switchToBlock(m_blk);
                    try self.b.sealBlock(m_blk);
                    try self.locals.appendSlice(self.gpa, shared_vars);
                } else {
                    try self.bindPattern(lhs, val, declared_ty);
                }
            }
        },
        .pat_slice => {
            const base_ty = self.tctx.derefAll(val.ty);
            const is_fixed_array = base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .array;
            const fixed_len: u32 = if (is_fixed_array) self.tctx.types.items(.b)[base_ty] else 0;
            const sl = try self.coerceToByteSlice(val);
            const elem = self.tctx.sliceElemType(sl.ty) orelse return error.UnsupportedConstruct;
            const elem_stride = @max(self.tctx.layoutOf(elem).size, 1);
            const pats = a.extra_data.items[lhs..rhs];
            const rest = sliceRestIndex(self, pats);
            const count = pats.len - @as(usize, @intFromBool(rest != null));
            const statically_ok = is_fixed_array and (if (rest == null) count == fixed_len else count <= fixed_len);
            if (!statically_ok) {
                try self.emitBoundsCheck(try self.b.cmp(if (rest == null) .cmp_eq else .cmp_ule, try self.b.constU64(count), sl.len));
            }
            for (pats, 0..) |pat, i| {
                if (rest == i) continue;
                // Load bare scalars and slice descriptors by value. Constructors
                // retain the slice borrow for their nested field bindings.
                const is_bare_binding = (a.nodes.items(.tag)[pat] == .pat_ident and a.nodes.items(.lhs)[pat] == parser.null_node) or
                    a.nodes.items(.tag)[pat] == .pat_path;
                const by_value = is_bare_binding and
                    (self.tctx.isFatSlice(elem) or !self.tctx.isAggregate(elem));
                const parent = if (by_value) base_ty else val.ty;
                if (i < (rest orelse pats.len)) {
                    try self.bindProjectedPattern(pat, parent, sl.val, @intCast(i * elem_stride), elem);
                } else if (statically_ok) {
                    const idx = fixed_len - (pats.len - i);
                    try self.bindProjectedPattern(pat, parent, sl.val, @intCast(idx * elem_stride), elem);
                } else {
                    const index = try self.b.sub(sl.len, try self.b.constU64(pats.len - i));
                    const ptr = try self.b.gep(sl.val, index, elem_stride);
                    try self.bindProjectedPattern(pat, parent, ptr, 0, elem);
                }
            }
        },
        .pat_tuple => {
            if (groupedPattern(self, pat_node)) |inner| return self.bindPattern(inner, val, declared_ty);
            // Unit has no fields to project, including inside a variant.
            if (sty == typeck.TY_VOID and lhs == rhs) return;
            if (sty_tag != .tuple) return error.UnsupportedConstruct;
            const tuple = try self.loadThroughRefs(val);
            for (a.extra_data.items[lhs..rhs], 0..) |pat, i| {
                if (a.nodes.items(.tag)[pat] == .pat_rest) break;
                const field = self.tupleField(sty, @intCast(i)) orelse return error.UnsupportedConstruct;
                try self.bindProjectedPattern(pat, val.ty, tuple.val, field.offset, field.ty);
            }
        },
        .pat_ref => {
            // `|&b|` or `Some(&s)`: dereference pointer value and bind inner pattern!
            const inner_ty = self.tctx.derefType(val.ty);
            const derefed = try self.emitLoadTyped(try self.toScalar(val), 0, inner_ty);
            try self.bindPattern(lhs, derefed, inner_ty);
        },
        .pat_ident => {
            const name = try self.ws.interner.intern(self.gpa, self.tokSlice(main_tok));
            if (sty_tag == .enum_ty and lhs == parser.null_node) {
                if (scopedVariant(self, name)) |found| {
                    if (found.enum_ty == sty) return;
                }
            }
            try self.bindVal(name, val, declared_ty);
            if (lhs != parser.null_node) try self.bindPattern(lhs, val, declared_ty);
        },
        .pat_path => {
            if (rhs > lhs) {
                const txt = self.tokSlice(rhs - 1);
                if (std.mem.eql(u8, txt, "None") or std.mem.eql(u8, txt, "_")) return;
                const sym = try self.ws.interner.intern(self.gpa, txt);
                // Don't bind unit enum variants or constants as variables!
                if (sty_tag == .enum_ty and self.tctx.lookupEnumVariant(sty, sym) != null) return;
                if (self.lookupScopedConst(sym) != null) return;
                try self.bindVal(sym, val, declared_ty);
            }
        },
        .pat_tuple_struct => {
            const vname = self.tokSlice(self.patternLeafToken(pat_node));
            const inner_pats = a.extra_data.items[lhs..rhs];
            if (@import("stdlib.zig").netOwner(self, sty) == .IpAddr and inner_pats.len == 1) {
                const raw = try self.toScalar(try self.loadThroughRefs(val));
                const payload: PatternPayload = if (std.mem.eql(u8, vname, "V6")) .v6 else if (std.mem.eql(u8, vname, "V4")) .v4 else return error.UnsupportedConstruct;
                const ip = try payload.load(self, raw);
                return self.bindPattern(inner_pats[0], ip, ip.ty);
            }
            if (addressPattern(self, pat_node, sty)) |_| {
                if (inner_pats.len != 1) return error.UnsupportedConstruct;
                return self.bindPattern(inner_pats[0], val, val.ty);
            }
            if (inner_pats.len == 0) return;

            if (sty_tag == .cow_ty) {
                const payload_ty = if (std.mem.eql(u8, vname, "Owned")) try self.cowOwnedType(sty) else (try self.coerceToByteSlice(val)).ty;
                return self.bindPayloadPattern(inner_pats[0], val.val, 8, payload_ty);
            }
            if (sty_tag == .option_ty and std.mem.eql(u8, vname, "Some")) {
                const inner_ty = self.tctx.resolveType(self.tctx.types.items(.a)[sty]);
                try self.bindProjectedPattern(inner_pats[0], val.ty, try self.toScalar(val), 8, inner_ty);
                return;
            }
            if (sty_tag == .result_ty) {
                if (std.mem.eql(u8, vname, "Ok")) {
                    const ok_ty = self.tctx.types.items(.a)[sty];
                    if (ok_ty == typeck.TY_VOID) {
                        try self.bindPattern(inner_pats[0], .{ .kind = .void_val, .ty = typeck.TY_VOID }, typeck.TY_VOID);
                    } else {
                        try self.bindProjectedPattern(inner_pats[0], val.ty, try self.toScalar(val), 8, ok_ty);
                    }
                    return;
                }
                if (std.mem.eql(u8, vname, "Err")) {
                    const err_ty = self.tctx.types.items(.b)[sty];
                    if (err_ty == typeck.TY_VOID) {
                        try self.bindPattern(inner_pats[0], .{ .kind = .void_val, .ty = typeck.TY_VOID }, typeck.TY_VOID);
                    } else {
                        try self.bindProjectedPattern(inner_pats[0], val.ty, try self.toScalar(val), 8, err_ty);
                    }
                    return;
                }
            }
            if (sty_tag == .enum_ty) {
                const vsym = try self.ws.interner.intern(self.gpa, vname);
                if (self.tctx.lookupEnumVariant(sty, vsym)) |vloc| {
                    var off: u32 = 8;
                    for (inner_pats, 0..) |ip, idx| {
                        if (a.nodes.items(.tag)[ip] == .pat_rest) break;
                        const pt = if (idx < vloc.payload_tys.len) vloc.payload_tys[idx] else typeck.TY_U64;
                        const fl = self.tctx.layoutOf(pt);
                        const al = @max(fl.@"align", 1);
                        off = (off +| (al - 1)) & ~(al - 1);
                        try self.bindProjectedPattern(ip, val.ty, try self.toScalar(val), off, pt);
                        off +|= fl.size;
                    }
                }
            }
            if (sty_tag == .struct_ty) {
                const base = try self.loadThroughRefs(val);
                for (inner_pats, 0..) |ip, idx| {
                    if (a.nodes.items(.tag)[ip] == .pat_rest) break;
                    const floc = try tuplePatternField(self, sty, idx);
                    try self.bindProjectedPattern(ip, val.ty, base.val, floc.offset, floc.ty);
                }
            }
        },
        .pat_struct => {
            const vname = self.tokSlice(self.patternLeafToken(pat_node));
            const inner_pats = a.extra_data.items[lhs..rhs];
            if (sty_tag == .enum_ty) {
                const vsym = try self.ws.interner.intern(self.gpa, vname);
                if (self.tctx.lookupEnumVariant(sty, vsym)) |vloc| {
                    for (inner_pats) |fp| {
                        const ftag = a.nodes.items(.tag)[fp];
                        if (ftag == .pat_rest) continue;
                        const fname = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[fp]));
                        const sub_pat = if (ftag == .pat_field) a.nodes.items(.lhs)[fp] else fp;
                        var off: u32 = 8;
                        for (vloc.payload_tys, 0..) |pt, pidx| {
                            const pl = self.tctx.layoutOf(pt);
                            const al = @max(pl.@"align", 1);
                            off = (off +| (al - 1)) & ~(al - 1);
                            if (pidx < vloc.field_names.len and vloc.field_names[pidx] == fname) {
                                try self.bindProjectedPattern(sub_pat, val.ty, try self.toScalar(val), off, pt);
                                break;
                            }
                            off +|= pl.size;
                        }
                    }
                }
            } else if (sty_tag == .struct_ty) {
                for (inner_pats) |fp| {
                    const ftag = a.nodes.items(.tag)[fp];
                    if (ftag == .pat_rest) continue;
                    const fname = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[fp]));
                    const sub_pat = if (ftag == .pat_field) a.nodes.items(.lhs)[fp] else fp;
                    if (self.tctx.lookupStructField(sty, fname)) |floc| {
                        try self.bindProjectedPattern(sub_pat, val.ty, try self.toScalar(val), floc.offset, floc.ty);
                    }
                }
            }
        },
        else => {},
    }
}

pub fn patHasBindings(self: *const FnLowerer, pat_node: NodeIndex) bool {
    if (pat_node == parser.null_node) return false;
    const a = self.ast();
    const tag = a.nodes.items(.tag)[pat_node];
    const lhs = a.nodes.items(.lhs)[pat_node];
    const rhs = a.nodes.items(.rhs)[pat_node];
    return switch (tag) {
        .pat_wild, .pat_lit, .pat_range, .pat_rest => false,
        .pat_ident => true,
        .pat_ref => self.patHasBindings(lhs),
        .pat_field => self.patHasBindings(lhs),
        .pat_or => self.patHasBindings(lhs) or self.patHasBindings(rhs),
        .pat_tuple, .pat_tuple_struct, .pat_struct, .pat_slice => blk: {
            for (a.extra_data.items[lhs..rhs]) |sub| {
                if (self.patHasBindings(sub)) break :blk true;
            }
            break :blk false;
        },
        .pat_path => blk: {
            if (rhs <= lhs) break :blk false;
            const txt = self.tokSlice(rhs - 1);
            if (txt.len == 0 or (txt[0] >= 'A' and txt[0] <= 'Z') or std.mem.eql(u8, txt, "_")) break :blk false;
            break :blk true;
        },
        else => false,
    };
}

pub fn bindProjectedPattern(self: *FnLowerer, pat: NodeIndex, parent: TypeId, base: ValueId, offset: u32, ty: TypeId) anyerror!void {
    const tag = self.tctx.types.items(.tag)[self.tctx.resolveType(parent)];
    if (tag != .ref_imm and tag != .ref_mut) return self.bindPayloadPattern(pat, base, offset, ty);

    // Carry the borrow through nested constructors such as Some(Filter(f)).
    const ptr = if (offset == 0) base else try self.b.gep(base, try self.b.constU64(offset), 1);
    const ref_ty = try self.tctx.internRef(self.gpa, ty, tag == .ref_mut);
    try self.bindPattern(pat, .{ .kind = .scalar, .ty = ref_ty, .val = ptr }, ref_ty);
}

/// Binds a payload field at `(base_ptr + offset)`, supporting `ref byte` (`(rhs & 2) != 0`)
/// by taking the in-place address `base_ptr + offset` without copying!
pub fn bindPayloadPattern(self: *FnLowerer, pat_node: NodeIndex, base_ptr: ValueId, offset: u32, payload_ty: TypeId) anyerror!void {
    const a = self.ast();
    if (a.nodes.items(.tag)[pat_node] == .pat_ident) {
        const flags = a.nodes.items(.rhs)[pat_node];
        if (flags != parser.null_node and (flags & 2) != 0) {
            // `ref x` / `ref mut x`: bind pointer to `(base_ptr + offset)` directly!
            const is_mut = (flags & 1) != 0;
            const ref_ptr = if (offset == 0) base_ptr else try self.b.gep(base_ptr, try self.b.constU64(offset), 1);
            const ref_ty = try self.tctx.internRef(self.gpa, payload_ty, is_mut);
            const name = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[pat_node]));
            try self.bindVal(name, .{ .kind = .scalar, .ty = ref_ty, .val = ref_ptr }, ref_ty);
            return;
        }
    }
    const loaded = try self.emitLoadTyped(base_ptr, offset, payload_ty);
    try self.bindPattern(pat_node, loaded, payload_ty);
}

// =========================================================================
// Control Flow (`if` / `if let` / `match` / `while` / `for` / `loop`)
// =========================================================================

// Walk both associativities without recursing down a long left spine.
pub const ConditionClauses = struct {
    next_node: NodeIndex,
    pending: std.ArrayListUnmanaged(NodeIndex) = .empty,

    pub fn next(it: *ConditionClauses, gpa: Allocator, a: *const parser.Ast, l: *const lexer.LexResult) Allocator.Error!?NodeIndex {
        var n = it.next_node;
        if (n == parser.null_node) return null;
        while (a.nodes.items(.tag)[n] == .expr_binary and
            l.tokens.items(.tag)[a.nodes.items(.main_tok)[n]] == .amp_amp)
        {
            try it.pending.append(gpa, a.nodes.items(.rhs)[n]);
            n = a.nodes.items(.lhs)[n];
        }
        it.next_node = it.pending.pop() orelse parser.null_node;
        return n;
    }
};

// Leave the builder on the success edge with all pattern bindings live.
pub fn lowerCondition(self: *FnLowerer, root_node: NodeIndex, failure: BlockId) anyerror!bool {
    const a = self.ast();
    var clauses: ConditionClauses = .{ .next_node = root_node };
    defer clauses.pending.deinit(self.gpa);
    while (try clauses.next(self.gpa, a, self.lexed())) |n| {
        const is_let = a.nodes.items(.tag)[n] == .expr_let_cond;
        const pat = if (is_let) a.nodes.items(.lhs)[n] else parser.null_node;
        const value = try self.lowerExpr(if (is_let) a.nodes.items(.rhs)[n] else n);
        if (self.recovering and value.ty == typeck.TY_ERROR) return false;
        const passed: ?ValueId = if (is_let) try self.emitPatCondition(pat, value) else try self.toScalar(value);
        const success = try self.b.createBlock();
        if (passed) |test_val| {
            try self.b.branch(test_val, success, failure);
        } else {
            try self.b.jump(success);
        }
        self.b.switchToBlock(success);
        try self.b.sealBlock(success);
        if (is_let) try self.bindPattern(pat, value, value.ty);
    }
    return true;
}

pub fn lowerIfExpr(self: *FnLowerer, span_s: u32, span_e: u32, expected_ty: TypeId) anyerror!Val {
    const elems = self.ast().extra_data.items[span_s..span_e];
    const cond_node = elems[0];
    const then_node = elems[1];
    const else_node = elems[2];

    const else_blk = try self.b.createBlock();
    const merge_blk = try self.b.createBlock();
    const saved_then_locals = self.locals.items.len;
    errdefer self.locals.shrinkRetainingCapacity(saved_then_locals);
    if (!try self.lowerCondition(cond_node, else_blk)) {
        self.locals.shrinkRetainingCapacity(saved_then_locals);
        return self.poisonVal();
    }
    const hint_ty = try self.inferBranchHint(elems, expected_ty, .{ .expr_if = saved_then_locals });
    const res_var = self.allocVarId();
    const res_len_var = self.allocVarId();
    var agg_slot: ValueId = NONE;
    var result_ty: TypeId = typeck.TY_VOID;
    var result_kind: ValKind = .void_val;
    var any_reaches_merge = false;

    if (hint_ty != typeck.TY_ERROR and self.tctx.isAggregate(hint_ty)) {
        const layout = self.tctx.layoutOf(hint_ty);
        agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        result_ty = hint_ty;
        result_kind = .agg_ptr;
    }

    const then_v = try self.coercePair(try self.lowerExprWithHint(then_node, hint_ty), hint_ty);
    self.locals.shrinkRetainingCapacity(saved_then_locals);
    if (self.recovering and then_v.ty == typeck.TY_ERROR) return self.poisonVal();
    if (!self.isTerminated()) {
        any_reaches_merge = true;
        if (then_v.kind == .agg_ptr) {
            try self.refineAggregate(agg_slot, &result_ty, then_v.ty);
            if (agg_slot == NONE) {
                const layout = self.tctx.layoutOf(then_v.ty);
                agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                result_ty = then_v.ty;
                result_kind = .agg_ptr;
            }
            try self.emitStoreTyped(agg_slot, 0, result_ty, then_v);
        } else if (isPairKind(then_v.kind)) {
            try self.b.writeVar(res_var, self.b.current_block, then_v.val);
            try self.b.writeVar(res_len_var, self.b.current_block, then_v.len);
            result_ty = then_v.ty;
            result_kind = then_v.kind;
        } else if (then_v.kind == .scalar) {
            try self.b.writeVar(res_var, self.b.current_block, then_v.val);
            result_ty = then_v.ty;
            result_kind = .scalar;
        }
        try self.b.jump(merge_blk);
    }

    self.b.switchToBlock(else_blk);
    try self.b.sealBlock(else_blk);
    if (else_node != parser.null_node) {
        // An empty Vec leaves its element unconstrained. Infer the other
        // arm independently; both arms share the same fixed-size header.
        const infer_elem = self.tctx.types.items(.tag)[result_ty] == .vec_ty and
            self.tctx.types.items(.a)[result_ty] == typeck.TY_ERROR;
        const else_hint: TypeId = if (infer_elem)
            typeck.TY_ERROR
        else if (expected_ty != typeck.TY_ERROR and !typeHasUnknown(self.tctx, expected_ty))
            expected_ty
        else if (result_ty != typeck.TY_VOID and result_ty != typeck.TY_U64 and !typeHasUnknown(self.tctx, result_ty))
            result_ty
        else if (hint_ty != typeck.TY_ERROR)
            hint_ty
        else if (result_ty != typeck.TY_VOID and result_ty != typeck.TY_U64)
            result_ty
        else
            typeck.TY_ERROR;
        const else_v = try self.coercePair(try self.lowerExprWithHint(else_node, else_hint), else_hint);
        if (self.recovering and else_v.ty == typeck.TY_ERROR) return self.poisonVal();
        if (!self.isTerminated()) {
            any_reaches_merge = true;
            if (else_v.kind == .agg_ptr) {
                try self.refineAggregate(agg_slot, &result_ty, else_v.ty);
                if (agg_slot == NONE) {
                    const layout = self.tctx.layoutOf(else_v.ty);
                    agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                    result_ty = else_v.ty;
                    result_kind = .agg_ptr;
                }
                try self.emitStoreTyped(agg_slot, 0, result_ty, else_v);
            } else if (isPairKind(else_v.kind)) {
                try self.b.writeVar(res_var, self.b.current_block, else_v.val);
                try self.b.writeVar(res_len_var, self.b.current_block, else_v.len);
                if (result_kind == .void_val) {
                    result_ty = else_v.ty;
                    result_kind = else_v.kind;
                }
            } else if (else_v.kind == .scalar) {
                try self.b.writeVar(res_var, self.b.current_block, else_v.val);
                if (result_kind == .void_val) {
                    result_ty = else_v.ty;
                    result_kind = .scalar;
                } else if (result_ty == typeck.TY_U64 and else_v.ty != typeck.TY_U64 and self.tctx.isInt(else_v.ty)) {
                    result_ty = else_v.ty;
                }
            }
            try self.b.jump(merge_blk);
        }
    } else {
        any_reaches_merge = true;
        if (result_kind == .scalar) {
            try self.b.writeVar(res_var, self.b.current_block, try self.b.constU64(0));
        } else if (isPairKind(result_kind)) {
            const z = try self.b.constU64(0);
            try self.b.writeVar(res_var, self.b.current_block, z);
            try self.b.writeVar(res_len_var, self.b.current_block, z);
        }
        try self.b.jump(merge_blk);
    }

    self.b.switchToBlock(merge_blk);
    try self.b.sealBlock(merge_blk);

    if (!any_reaches_merge) {
        try self.emitReturnVal(.{ .kind = .void_val, .ty = typeck.TY_VOID });
        return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    }
    if (result_kind == .agg_ptr) return .{ .kind = .agg_ptr, .ty = result_ty, .val = agg_slot };
    if (isPairKind(result_kind)) {
        return .{ .kind = pairKind(self.tctx, result_ty), .ty = result_ty, .val = try self.b.readVar(res_var, merge_blk), .len = try self.b.readVar(res_len_var, merge_blk) };
    }
    if (result_kind == .scalar) return .{ .kind = .scalar, .ty = result_ty, .val = try self.b.readVar(res_var, merge_blk) };
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub fn lowerMatchExpr(self: *FnLowerer, span_s: u32, span_e: u32, expected_ty: TypeId) anyerror!Val {
    const a = self.ast();
    const items = a.extra_data.items[span_s..span_e];
    if (items.len == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };

    const scrutinee_hint: TypeId = for (items[1..]) |arm| {
        if (a.cfg_disabled_nodes.contains(arm)) continue;
        const ty = try self.patternHint(a.nodes.items(.lhs)[arm]);
        if (ty != typeck.TY_ERROR) break ty;
    } else typeck.TY_ERROR;
    const scrut = try self.lowerExprWithHint(items[0], scrutinee_hint);
    if (self.recovering and scrut.ty == typeck.TY_ERROR) return self.poisonVal();
    var arms = items[1..];
    while (arms.len != 0 and a.cfg_disabled_nodes.contains(arms[arms.len - 1])) arms = arms[0 .. arms.len - 1];
    if (arms.len == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };

    const merge_blk = try self.b.createBlock();
    const hint_ty = try self.inferMatchResultHint(arms, scrut.ty, expected_ty);
    const res_var = self.allocVarId();
    const res_len_var = self.allocVarId();
    var agg_slot: ValueId = NONE;
    var res_ty: TypeId = typeck.TY_VOID;
    var res_kind: ValKind = .void_val;
    var any_merged = false;

    if (hint_ty != typeck.TY_ERROR and self.tctx.isAggregate(hint_ty)) {
        const layout = self.tctx.layoutOf(hint_ty);
        agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        res_ty = hint_ty;
        res_kind = .agg_ptr;
    }

    for (arms, 0..) |arm_node, arm_idx| {
        if (a.cfg_disabled_nodes.contains(arm_node)) continue;
        const pat_node = a.nodes.items(.lhs)[arm_node];
        if (addressPattern(self, pat_node, scrut.ty) == false) continue;
        const body_node = a.nodes.items(.rhs)[arm_node];
        const guard_opt = a.match_arm_guards.get(arm_node);
        const is_last = (arm_idx + 1 == arms.len);

        const arm_blk = try self.b.createBlock();
        const next_blk = if (!is_last or guard_opt != null) try self.b.createBlock() else merge_blk;

        var is_unconditional = (is_last and guard_opt == null);
        const pat_cond: ?ValueId = if (is_unconditional) null else try self.emitPatCondition(pat_node, scrut);
        if (guard_opt) |guard_expr| {
            const guard_blk = try self.b.createBlock();
            if (pat_cond) |cond_v| {
                try self.b.branch(cond_v, guard_blk, next_blk);
            } else {
                try self.b.jump(guard_blk);
            }
            self.b.switchToBlock(guard_blk);
            try self.b.sealBlock(guard_blk);
            const saved_g = self.locals.items.len;
            try self.bindPattern(pat_node, scrut, scrut.ty);
            const guard = try self.lowerExprWithHint(guard_expr, typeck.TY_BOOL);
            self.locals.shrinkRetainingCapacity(saved_g);
            if (self.recovering and guard.ty == typeck.TY_ERROR) return self.poisonVal();
            const gv = try self.toScalar(guard);
            if (!self.isTerminated()) {
                try self.b.branch(gv, arm_blk, next_blk);
            }
        } else if (pat_cond) |cond_v| {
            try self.b.branch(cond_v, arm_blk, next_blk);
        } else {
            is_unconditional = true;
            try self.b.jump(arm_blk);
        }

        self.b.switchToBlock(arm_blk);
        try self.b.sealBlock(arm_blk);
        const saved_locals = self.locals.items.len;
        const arm_locks = self.held_locks.items.len;
        defer self.held_locks.shrinkRetainingCapacity(arm_locks);
        try self.bindPattern(pat_node, scrut, scrut.ty);
        const bv = try self.coercePair(try self.lowerExprWithHint(body_node, if (res_ty != typeck.TY_VOID) res_ty else hint_ty), if (res_ty != typeck.TY_VOID) res_ty else hint_ty);
        self.locals.shrinkRetainingCapacity(saved_locals);
        if (self.recovering and bv.ty == typeck.TY_ERROR) return self.poisonVal();

        if (!self.isTerminated()) {
            any_merged = true;
            if (bv.kind == .agg_ptr) {
                try self.refineAggregate(agg_slot, &res_ty, bv.ty);
                if (agg_slot == NONE) {
                    const layout = self.tctx.layoutOf(bv.ty);
                    agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                    res_ty = bv.ty;
                    res_kind = .agg_ptr;
                }
                try self.emitStoreTyped(agg_slot, 0, res_ty, bv);
            } else if (isPairKind(bv.kind)) {
                try self.b.writeVar(res_var, self.b.current_block, bv.val);
                try self.b.writeVar(res_len_var, self.b.current_block, bv.len);
                res_ty = bv.ty;
                res_kind = bv.kind;
            } else if (bv.kind == .scalar) {
                try self.b.writeVar(res_var, self.b.current_block, bv.val);
                res_ty = bv.ty;
                res_kind = .scalar;
            }
            try self.releaseLocks(arm_locks, 0);
            try self.b.jump(merge_blk);
        }

        if (is_unconditional) {
            if (!is_last) {
                self.b.switchToBlock(next_blk);
                try self.b.sealBlock(next_blk);
                try self.b.jump(merge_blk);
            }
            break;
        }
        if (!is_last or guard_opt != null) {
            self.b.switchToBlock(next_blk);
            try self.b.sealBlock(next_blk);
            if (is_last) {
                try self.b.jump(merge_blk);
            }
        }
    }

    self.b.switchToBlock(merge_blk);
    try self.b.sealBlock(merge_blk);
    if (!any_merged) {
        try self.emitReturnVal(.{ .kind = .void_val, .ty = typeck.TY_VOID });
        return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    }
    if (res_kind == .agg_ptr) return .{ .kind = .agg_ptr, .ty = res_ty, .val = agg_slot };
    if (isPairKind(res_kind)) {
        return .{ .kind = pairKind(self.tctx, res_ty), .ty = res_ty, .val = try self.b.readVar(res_var, merge_blk), .len = try self.b.readVar(res_len_var, merge_blk) };
    }
    if (res_kind == .scalar) return .{ .kind = .scalar, .ty = res_ty, .val = try self.b.readVar(res_var, merge_blk) };
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub fn loopLabel(self: *FnLowerer, tok: u32) []const u8 {
    const tags = self.lexed().tokens.items(.tag);
    return if (tok >= 2 and tags[tok - 2] == .lifetime and tags[tok - 1] == .colon) self.tokSlice(tok - 2) else "";
}

pub fn lowerWhileExpr(self: *FnLowerer, loop_tok: u32, cond_node: NodeIndex, body_node: NodeIndex) anyerror!Val {
    const hdr_blk = try self.b.createBlock();
    const exit_blk = try self.b.createBlock();

    try self.b.jump(hdr_blk);
    self.b.switchToBlock(hdr_blk);
    const saved = self.locals.items.len;
    defer self.locals.shrinkRetainingCapacity(saved);
    if (!try self.lowerCondition(cond_node, exit_blk)) return self.poisonVal();
    try self.loops.append(self.gpa, .{
        .label = self.loopLabel(loop_tok),
        .continue_blk = hdr_blk,
        .break_blk = exit_blk,
        .break_var = null,
        .break_ty = typeck.TY_VOID,
        .has_break_val = false,
    });
    _ = try self.lowerBlock(body_node);
    _ = self.loops.pop();
    if (!self.isTerminated()) {
        try self.b.jump(hdr_blk);
    }

    try self.b.sealBlock(hdr_blk);
    self.b.switchToBlock(exit_blk);
    try self.b.sealBlock(exit_blk);
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub fn lowerLoopExpr(self: *FnLowerer, loop_tok: u32, body_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    _ = hint_ty;
    const hdr_blk = try self.b.createBlock();
    const exit_blk = try self.b.createBlock();
    const bvar = self.allocVarId();

    try self.b.jump(hdr_blk);

    self.b.switchToBlock(hdr_blk);
    try self.loops.append(self.gpa, .{
        .label = self.loopLabel(loop_tok),
        .continue_blk = hdr_blk,
        .break_blk = exit_blk,
        .break_var = bvar,
        .break_ty = typeck.TY_VOID,
        .has_break_val = false,
    });
    _ = try self.lowerBlock(body_node);
    const lctx = self.loops.pop().?;
    if (!self.isTerminated()) {
        try self.b.jump(hdr_blk);
    }

    try self.b.sealBlock(hdr_blk);
    self.b.switchToBlock(exit_blk);
    try self.b.sealBlock(exit_blk);
    if (lctx.has_break_val and lctx.break_kind != .void_val) {
        return .{
            .kind = lctx.break_kind,
            .ty = lctx.break_ty,
            .val = try self.b.readVar(bvar, exit_blk),
            .len = if (lctx.break_len_var) |len| try self.b.readVar(len, exit_blk) else NONE,
        };
    }
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub fn formatOk(self: *FnLowerer) !Val {
    const result_ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, typeck.TY_I64);
    return self.emitResultOk(.{ .kind = .void_val, .ty = typeck.TY_VOID }, result_ty);
}

pub fn literalBytes(self: *FnLowerer, bytes: []const u8, ty: TypeId) !Val {
    const off = try self.out.module.addRodata(self.gpa, bytes);
    return .{
        .kind = .slice,
        .ty = ty,
        .val = try self.b.strPtr(off, @intCast(bytes.len)),
        .len = try self.b.constU64(bytes.len),
    };
}

pub fn formatLiteral(self: *FnLowerer, dest: Val, bytes: []const u8) !void {
    if (bytes.len != 0) try self.extendVec(dest, try self.literalBytes(bytes, typeck.TY_SLICE_U8));
}

pub fn formatInteger(self: *FnLowerer, dest: Val, value: Val, spec: []const u8) !void {
    const suffix = if (spec.len == 0) 0 else spec[spec.len - 1];
    const hex = suffix == 'x' or suffix == 'X';
    const alt = hex and spec.len >= 2 and spec[0] == '#';
    const hex_width_str = if (alt) spec[1 .. spec.len - 1] else if (hex) spec[0 .. spec.len - 1] else "";
    const decimal_pad = spec.len > 1 and spec[0] == '0' and !hex;
    if (!hex and !decimal_pad and spec.len != 0 and !std.mem.eql(u8, spec, "?")) return error.UnsupportedConstruct;
    const width = if (hex and hex_width_str.len > 0)
        try std.fmt.parseInt(u16, hex_width_str, 10)
    else if (decimal_pad)
        try std.fmt.parseInt(u16, spec[1..], 10)
    else
        1;
    if (alt) try self.formatLiteral(dest, if (suffix == 'X') "0X" else "0x");
    const b = &self.b;
    const zero = try b.constU64(0);
    const radix = try b.constU64(if (hex) 16 else 10);
    const wide = value.kind == .int128;
    var initial_hi = value.len;
    var initial = value.val;
    const bits = self.tctx.layoutOf(value.ty).size * 8;
    if (hex and bits < 64) {
        initial = try b.bitAnd(initial, try b.constU64((@as(u64, 1) << @intCast(bits)) - 1));
    } else if (!hex and self.tctx.isSigned(value.ty)) {
        const neg = try b.cmp(.cmp_lt, if (wide) initial_hi else initial, zero);
        if (wide) {
            const magnitude = try self.select128(neg, try self.negate128(value), value);
            initial = magnitude.val;
            initial_hi = magnitude.len;
        } else {
            initial = try b.select(.u64, neg, try b.sub(zero, initial), initial);
        }
        const sign = try self.emitEntryAlloca(1, 1);
        try b.store8(sign, try b.constU64('-'), 0);
        try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = sign, .len = neg });
    }

    // Generate digits backwards so the entire result needs one append.
    const capacity = @max(width, 39);
    const buf = try self.emitEntryAlloca(capacity, 1);
    const end = try b.add(buf, try b.constU64(capacity));
    const lo = self.allocVarId();
    const hi = self.allocVarId();
    const cursor = self.allocVarId();
    try b.writeVar(lo, b.current_block, initial);
    if (wide) try b.writeVar(hi, b.current_block, initial_hi);
    try b.writeVar(cursor, b.current_block, end);
    const loop = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(loop);
    b.switchToBlock(loop);
    const n = try b.readVar(lo, loop);
    const ptr = try b.sub(try b.readVar(cursor, loop), try b.constU64(1));
    var next: ValueId = undefined;
    var remaining: ValueId = undefined;
    var digit: ValueId = undefined;
    if (wide) {
        // Divide high to low. A remainder below 16 plus the next
        // 32-bit limb always fits in a single machine word.
        const upper = try b.readVar(hi, loop);
        const rest = try b.udiv(upper, radix);
        const shift = try b.constU64(32);
        const carry = try b.sub(upper, try b.mul(rest, radix));
        const middle = try b.bitOr(try b.shl(carry, shift), try b.lsr(n, shift));
        const q = try b.udiv(middle, radix);
        const low = try b.bitOr(try b.shl(try b.sub(middle, try b.mul(q, radix)), shift), try b.bitAnd(n, try b.constU64(0xffff_ffff)));
        const tail = try b.udiv(low, radix);
        digit = try b.sub(low, try b.mul(tail, radix));
        next = try b.bitOr(try b.shl(q, shift), tail);
        try b.writeVar(hi, loop, rest);
        remaining = try b.bitOr(next, rest);
    } else {
        next = try b.udiv(n, radix);
        digit = try b.sub(n, try b.mul(next, radix));
        remaining = next;
    }
    const letter = try b.constU64(if (suffix == 'X') 'A' - 10 else 'a' - 10);
    const base = try b.select(.u64, try b.cmp(.cmp_ult, digit, try b.constU64(10)), try b.constU64('0'), letter);
    try b.store8(ptr, try b.add(base, digit), 0);
    try b.writeVar(lo, loop, next);
    try b.writeVar(cursor, loop, ptr);
    const len = try b.sub(end, ptr);
    const pad = try b.cmp(.cmp_ult, len, try b.constU64(width));
    try b.branch(try b.bitOr(pad, try b.cmp(.cmp_ne, remaining, zero)), loop, done);
    try b.sealBlock(loop);
    b.switchToBlock(done);
    try b.sealBlock(done);
    try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = len });
}

pub fn isBoxedError(self: *FnLowerer, ty: TypeId) bool {
    if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .box_ty) return false;
    const trait_sym = self.tctx.dynTraitSym(self.tctx.derefType(ty)) orelse return false;
    return std.mem.eql(u8, self.ws.interner.get(trait_sym), "Error");
}

// A message converted to Box<dyn Error> owns its bytes independently
// of the source frame. Keep the String header on the heap as well.
pub fn boxErrorMessage(self: *FnLowerer, ty: TypeId, source: Val) anyerror!Val {
    const string_ty = try self.tctx.internAnyhowError(self.gpa, self.ws);
    const message = try self.eraseError(source, string_ty);
    const size = self.tctx.layoutOf(string_ty).size;
    const ptr = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(size)});
    try self.emitStoreTyped(ptr, 0, string_ty, message);
    return .{ .kind = .dyn_obj, .ty = ty, .val = ptr, .len = try self.b.load64(ptr, 16) };
}

pub fn formatMethod(self: *FnLowerer, ty: TypeId, trait_name: []const u8) anyerror!FnId {
    const owner = self.tctx.structNameSym(ty) orelse return error.UnknownFunction;
    const trait_sym = self.ws.interner.lookup(trait_name) orelse return error.UnknownFunction;
    const fmt_sym = self.ws.interner.lookup("fmt") orelse return error.UnknownFunction;
    const method = self.lookupTraitMethod(ty, owner, trait_sym, fmt_sym) orelse return error.UnknownFunction;
    return ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, method, ty, @splat(typeck.TY_ERROR));
}

pub fn debugString(self: *FnLowerer, dest: Val, value: Val) !void {
    const bytes = try self.coerceToByteSlice(value);
    try self.formatLiteral(dest, "\"");
    const b = &self.b;
    const cursor = self.allocVarId();
    try b.writeVar(cursor, b.current_block, try b.constU64(0));
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(cursor, head);
    try b.branch(try b.cmp(.cmp_ult, i, bytes.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const ptr = try b.gep(bytes.val, i, 1);
    const ch = try b.load8(ptr, 0);
    const ascii = try b.createBlock();
    const high = try b.createBlock();
    const scalar = try b.createBlock();
    const invalid = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, ch, try b.constU64(128)), ascii, high);
    b.switchToBlock(high);
    try b.sealBlock(high);
    // Validate exactly one candidate scalar. A truncated suffix is invalid
    // and each of its bytes is escaped independently, as for OsStr.
    const wide = try b.select(.u64, try b.cmp(.cmp_ult, ch, try b.constU64(0xf0)), try b.constU64(3), try b.constU64(4));
    const width = try b.select(.u64, try b.cmp(.cmp_ult, ch, try b.constU64(0xe0)), try b.constU64(2), wide);
    const remaining = try b.sub(bytes.len, i);
    const bounded = try b.select(.u64, try b.cmp(.cmp_ult, remaining, width), remaining, width);
    const valid = try b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ ptr, bounded });
    try b.branch(valid, scalar, invalid);
    b.switchToBlock(scalar);
    try b.sealBlock(scalar);
    try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = bounded });
    try b.writeVar(cursor, b.current_block, try b.add(i, bounded));
    try b.jump(head);
    b.switchToBlock(invalid);
    try b.sealBlock(invalid);
    try self.formatLiteral(dest, "\\x");
    try self.formatInteger(dest, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = ch }, "02X");
    try b.writeVar(cursor, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    b.switchToBlock(ascii);
    try b.sealBlock(ascii);
    var start = ptr;
    var len = try b.constU64(1);
    inline for ("\x00\n\r\t\\\"", "0nrt\\\"") |raw, escaped| {
        const escape = try self.literalBytes(&.{ '\\', escaped }, typeck.TY_SLICE_U8);
        const matches = try b.cmp(.cmp_eq, ch, try b.constU64(raw));
        start = try b.select(.u64, matches, escape.val, start);
        len = try b.select(.u64, matches, escape.len, len);
    }
    try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = start, .len = len });
    try b.writeVar(cursor, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    try self.formatLiteral(dest, "\"");
}

pub fn debugSequence(self: *FnLowerer, dest: Val, value: Val, comptime style: enum { list, command }) anyerror!void {
    const slice = try self.coerceToByteSlice(value);
    const elem = self.tctx.sliceElemType(slice.ty) orelse return error.UnsupportedConstruct;
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    if (style == .list) try self.formatLiteral(dest, "[");
    const b = &self.b;
    const index = self.allocVarId();
    const zero = try b.constU64(0);
    try b.writeVar(index, b.current_block, zero);
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(index, head);
    try b.branch(try b.cmp(.cmp_ult, i, slice.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    var separator = try self.literalBytes(if (style == .list) ", " else " ", typeck.TY_SLICE_U8);
    separator.len = try b.select(.u64, try b.cmp(.cmp_eq, i, zero), zero, separator.len);
    try self.extendVec(dest, separator);
    const item = try self.emitLoadTyped(try b.gep(slice.val, i, stride), 0, elem);
    try self.formatValue(dest, item, "?");
    try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    if (style == .list) try self.formatLiteral(dest, "]");
}

// Scale the binary significand exactly before rounding to nearest-even.
// A floating multiply can turn a value just below a tie into a tie.
pub fn formatFixed(self: *FnLowerer, dest: Val, bits: ValueId, spec: []const u8) anyerror!void {
    const precision: u16 = if (spec.len == 0) 9 else try std.fmt.parseInt(u16, spec[1..], 10);
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const ten = try b.constU64(10);
    const exponent = try b.bitAnd(try b.lsr(bits, try b.constU64(52)), try b.constU64(2047));
    const fraction = try b.bitAnd(bits, try b.constU64((1 << 52) - 1));
    const special = try b.cmp(.cmp_eq, exponent, try b.constU64(2047));
    const nan = try b.bitAnd(special, try b.cmp(.cmp_ne, fraction, zero));
    var sign = try self.literalBytes("-", typeck.TY_SLICE_U8);
    sign.len = try b.select(.u64, nan, zero, try b.lsr(bits, try b.constU64(63)));
    try self.extendVec(dest, sign);
    const nonfinite = try b.createBlock();
    const finite = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(special, nonfinite, finite);
    b.switchToBlock(nonfinite);
    try b.sealBlock(nonfinite);
    var inf = try self.literalBytes("inf", typeck.TY_SLICE_U8);
    inf.val = try b.select(.u64, nan, (try self.literalBytes("NaN", typeck.TY_SLICE_U8)).val, inf.val);
    try self.extendVec(dest, inf);
    try b.jump(done);
    b.switchToBlock(finite);
    try b.sealBlock(finite);
    const subnormal = try b.cmp(.cmp_eq, exponent, zero);
    const mantissa = try b.select(.u64, subnormal, fraction, try b.bitOr(fraction, try b.constU64(1 << 52)));
    const power = try b.sub(try b.select(.u64, subnormal, one, exponent), try b.constU64(1075));
    const divide = try b.cmp(.cmp_lt, power, zero);
    const distance = try b.select(.u64, divide, try b.sub(zero, power), power);
    // Binary64 has at most 309 integer digits. Keep a big-endian decimal
    // coefficient, initially mantissa * 10^precision, with one carry digit.
    const size = 310 + @as(u32, precision);
    const data = try self.emitEntryAlloca(size, 1);
    const count = try b.constU64(size);
    const last = try b.constU64(size - 1);
    const init = try FormatLoop.begin(self, count);
    try b.store8(try b.add(data, init.index), zero, 0);
    try init.end(self);
    var m = mantissa;
    for (0..16) |i| {
        try b.store8(data, try b.urem(m, ten), @intCast(309 - i));
        m = try b.udiv(m, ten);
    }
    // Shift by up to 52 bits at a time. Both digit*factor+carry and
    // carry*10+digit fit into u64. Retain guard and sticky for ties.
    const chunk = try b.constU64(52);
    const guard = self.allocVarId();
    const sticky = self.allocVarId();
    const carry = self.allocVarId();
    try b.writeVar(guard, b.current_block, zero);
    try b.writeVar(sticky, b.current_block, zero);
    const shifts = try FormatLoop.begin(self, try b.udiv(try b.add(distance, try b.constU64(51)), chunk));
    const remaining = try b.sub(distance, try b.mul(shifts.index, chunk));
    const factor = try b.shl(one, try b.select(.u64, try b.cmp(.cmp_ult, remaining, chunk), remaining, chunk));
    try b.writeVar(carry, b.current_block, zero);
    const digits = try FormatLoop.begin(self, count);
    const ptr = try b.add(data, try b.select(.u64, divide, digits.index, try b.sub(last, digits.index)));
    const d = try b.load8(ptr, 0);
    const c = try b.readVar(carry, b.current_block);
    const n = try b.select(.u64, divide, try b.add(try b.mul(c, ten), d), try b.add(try b.mul(d, factor), c));
    const base = try b.select(.u64, divide, factor, ten);
    const q = try b.udiv(n, base);
    const r = try b.urem(n, base);
    try b.store8(ptr, try b.select(.u64, divide, q, r), 0);
    try b.writeVar(carry, b.current_block, try b.select(.u64, divide, r, q));
    try digits.end(self);
    const discarded = try b.readVar(carry, b.current_block);
    const half = try b.lsr(factor, one);
    const low = try b.bitAnd(discarded, try b.sub(half, one));
    const prior = try b.bitOr(try b.readVar(guard, b.current_block), try b.readVar(sticky, b.current_block));
    try b.writeVar(sticky, b.current_block, try b.bitOr(prior, low));
    try b.writeVar(guard, b.current_block, try b.cmp(.cmp_ule, half, discarded));
    try shifts.end(self);
    const odd = try b.bitAnd(try b.load8(try b.add(data, last), 0), one);
    const more = try b.cmp(.cmp_ne, try b.readVar(sticky, b.current_block), zero);
    const up = try b.bitAnd(try b.readVar(guard, b.current_block), try b.bitOr(odd, more));
    try b.writeVar(carry, b.current_block, up);
    const start = self.allocVarId();
    const end = self.allocVarId();
    const point = try b.constU64(310);
    try b.writeVar(start, b.current_block, try b.constU64(309));
    try b.writeVar(end, b.current_block, if (spec.len == 0) point else count);
    const round = try FormatLoop.begin(self, count);
    const offset = try b.sub(last, round.index);
    const addr = try b.add(data, offset);
    const sum = try b.add(try b.load8(addr, 0), try b.readVar(carry, b.current_block));
    const digit = try b.urem(sum, ten);
    try b.writeVar(carry, b.current_block, try b.udiv(sum, ten));
    try b.store8(addr, try b.add(digit, try b.constU64('0')), 0);
    const nonzero = try b.cmp(.cmp_ne, digit, zero);
    const left = try b.readVar(start, b.current_block);
    const right = try b.readVar(end, b.current_block);
    try b.writeVar(start, b.current_block, try b.select(.u64, try b.bitAnd(nonzero, try b.cmp(.cmp_ult, offset, left)), offset, left));
    try b.writeVar(end, b.current_block, try b.select(.u64, try b.bitAnd(nonzero, try b.cmp(.cmp_ule, right, offset)), try b.add(offset, one), right));
    try round.end(self);
    const first = try b.readVar(start, b.current_block);
    const len = try b.sub(try b.readVar(end, b.current_block), point);
    try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.add(data, first), .len = try b.sub(point, first) });
    if (precision != 0) {
        var dot = try self.literalBytes(".", typeck.TY_SLICE_U8);
        dot.len = try b.cmp(.cmp_ne, len, zero);
        try self.extendVec(dest, dot);
        try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.add(data, point), .len = len });
    }
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

// A counted loop with an unsealed backedge so its body may carry other SSA variables.
const FormatLoop = struct {
    head: BlockId,
    done: BlockId,
    index: ValueId,
    cursor: root.VarId,

    fn begin(self: *FnLowerer, count: ValueId) !FormatLoop {
        const b = &self.b;
        const cursor = self.allocVarId();
        try b.writeVar(cursor, b.current_block, try b.constU64(0));
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        try b.jump(head);
        b.switchToBlock(head);
        const index = try b.readVar(cursor, head);
        try b.branch(try b.cmp(.cmp_ult, index, count), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        return .{ .cursor = cursor, .head = head, .done = done, .index = index };
    }

    fn end(loop: FormatLoop, self: *FnLowerer) !void {
        const b = &self.b;
        try b.writeVar(loop.cursor, b.current_block, try b.add(loop.index, try b.constU64(1)));
        try b.jump(loop.head);
        try b.sealBlock(loop.head);
        b.switchToBlock(loop.done);
        try b.sealBlock(loop.done);
    }
};

fn formatFill(self: *FnLowerer, dest: Val, fill: []const u8, count: ValueId) !void {
    const literal = try self.literalBytes(fill, typeck.TY_SLICE_U8);
    const loop = try FormatLoop.begin(self, count);
    try self.extendVec(dest, literal);
    try loop.end(self);
}

fn formatField(self: *FnLowerer, dest: Val, value: Val, ty: TypeId, spec: []const u8) anyerror!void {
    const floating = self.tctx.isFloat(ty);
    const numeric = floating or self.tctx.isInt(ty);
    var alignment: u8 = if (numeric) '>' else '<';
    var fill: []const u8 = " ";
    var rest = spec;
    var first: usize = 1;
    while (first < spec.len and spec[first] & 0xc0 == 0x80) first += 1;
    if (first < spec.len and std.mem.indexOfScalar(u8, "<^>", spec[first]) != null) {
        fill = spec[0..first];
        rest = spec[first..];
    }
    if (std.mem.indexOfScalar(u8, "<^>", rest[0]) != null) {
        alignment = rest[0];
        rest = rest[1..];
    }
    const point = std.mem.indexOfScalar(u8, rest, '.') orelse rest.len;
    const width = if (point == 0) 0 else try std.fmt.parseInt(u32, rest[0..point], 10);
    const limit: u64 = if (point == rest.len or numeric) std.math.maxInt(u64) else try std.fmt.parseInt(u32, rest[point + 1 ..], 10);
    if (floating and width == 0) return self.formatFixed(dest, value.val, rest[point..]);
    const tag = self.tctx.types.items(.tag)[ty];
    const string = ty == typeck.TY_STR or tag == .string_ty or (tag == .cow_ty and self.tctx.types.items(.a)[ty] == typeck.TY_STR);
    var text = if (string) try self.coerceToByteSlice(value) else blk: {
        const tmp = try self.newBuffer(try self.tctx.internString(self.gpa));
        if (floating) {
            try self.formatFixed(tmp, value.val, rest[point..]);
        } else try self.formatValue(tmp, value, "");
        break :blk try self.coerceToByteSlice(tmp);
    };
    const b = &self.b;
    const zero = try b.constU64(0);
    const chars = self.allocVarId();
    const bytes = self.allocVarId();
    try b.writeVar(chars, b.current_block, zero);
    try b.writeVar(bytes, b.current_block, zero);
    // Include continuation bytes of the final accepted scalar.
    const loop = try FormatLoop.begin(self, text.len);
    const byte = try b.load8(try b.add(text.val, loop.index), 0);
    const lead = try b.cmp(.cmp_ne, try b.bitAnd(byte, try b.constU64(192)), try b.constU64(128));
    const n = try b.add(try b.readVar(chars, b.current_block), lead);
    try b.writeVar(chars, b.current_block, n);
    const keep = try b.cmp(.cmp_ule, n, try b.constU64(limit));
    try b.writeVar(bytes, b.current_block, try b.add(try b.readVar(bytes, b.current_block), keep));
    try loop.end(self);
    text.len = try b.readVar(bytes, b.current_block);
    const total = try b.readVar(chars, b.current_block);
    const cap = try b.constU64(limit);
    const used = try b.select(.u64, try b.cmp(.cmp_ult, total, cap), total, cap);
    const target = try b.constU64(width);
    const pad = try b.select(.u64, try b.cmp(.cmp_ult, used, target), try b.sub(target, used), zero);
    const left = if (alignment == '^') try b.lsr(pad, try b.constU64(1)) else if (alignment == '>') pad else zero;
    if (alignment != '<') try formatFill(self, dest, fill, left);
    try self.extendVec(dest, text);
    if (alignment != '>') try formatFill(self, dest, fill, try b.sub(pad, left));
}

pub fn formatValue(self: *FnLowerer, dest: Val, arg: Val, spec: []const u8) anyerror!void {
    // Preserve Box<dyn Error>'s owned message when formatting a borrowed field.
    const value = try self.loadThroughRefs(arg);
    const debug = std.mem.eql(u8, spec, "?") or std.mem.eql(u8, spec, "#?");
    if (spec.len != 0 and !debug and !std.mem.eql(u8, spec, "#")) {
        const target_ty = self.tctx.derefAll(value.ty);
        const last = spec[spec.len - 1];
        const integer_spec = self.tctx.isInt(target_ty) and (last == 'x' or last == 'X' or
            (spec[0] == '0' and std.mem.indexOfAny(u8, spec, "<^>.") == null));
        if (!integer_spec) return formatField(self, dest, value, target_ty, spec);
    }
    if (self.isBoxedError(value.ty))
        return self.extendVec(dest, .{ .kind = .agg_ptr, .ty = try self.tctx.internString(self.gpa), .val = value.val });
    const ty = self.tctx.derefAll(value.ty);
    const net = @import("stdlib.zig");
    const family = net.netOwner(self, ty);
    if (spec.len == 0) {
        if (receiveError(self, ty)) |kind| {
            const disconnected = "receiving on a closed channel";
            if (kind == .RecvError) return self.formatLiteral(dest, disconnected);
            const closed = try self.b.load64(value.val, 0);
            const a = try self.literalBytes(disconnected, typeck.TY_SLICE_U8);
            var msg = try self.literalBytes(if (kind == .RecvTimeoutError) "timed out waiting on channel" else "receiving on an empty channel", typeck.TY_SLICE_U8);
            msg.val = try self.b.select(.u64, closed, a.val, msg.val);
            msg.len = try self.b.select(.u64, closed, a.len, msg.len);
            return self.extendVec(dest, msg);
        }
    }
    const socket = family == .SocketAddr or family == .SocketAddrV4;
    if ((socket or family == .Ipv4Addr or family == .IpAddr) and (spec.len == 0 or debug)) {
        var ip = try net.netWord(self, value, ty);
        for (0..4) |i| {
            if (i != 0) {
                try self.formatLiteral(dest, ".");
                ip = try self.b.udiv(ip, try self.b.constU64(256));
            }
            const octet = try self.b.bitAnd(ip, try self.b.constU64(255));
            try self.formatInteger(dest, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = octet }, "");
        }
        if (socket) {
            try self.formatLiteral(dest, ":");
            const port = try self.fsMethod(value, "port", &.{}) orelse return error.UnsupportedConstruct;
            try self.formatInteger(dest, port, "");
        }
        return;
    }
    if (ty == try self.tctx.internIoError(self.gpa)) {
        const b = &self.b;
        const custom = try b.createBlock();
        const raw = try b.createBlock();
        const done = try b.createBlock();
        const tag = try b.bitAnd(value.val, try b.constU64(io_tag_mask));
        const non_custom = try b.createBlock();
        const simple = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, tag, try b.constU64(io_custom_tag)), custom, non_custom);
        b.switchToBlock(non_custom);
        try b.sealBlock(non_custom);
        try b.branch(try b.cmp(.cmp_eq, tag, try b.constU64(io_kind_tag)), simple, raw);
        b.switchToBlock(simple);
        try b.sealBlock(simple);
        const code = try self.signExtendFromType(value.val, typeck.TY_I32);
        var description = try self.literalBytes("other error", typeck.TY_SLICE_U8);
        inline for (.{ invalid_data_code, write_zero_code, interrupted_code, 32 }, .{
            "invalid data", "write zero", "operation interrupted", "broken pipe",
        }) |kind_code, label| {
            const matches = try b.cmp(.cmp_eq, code, try b.constU64(kind_code));
            const literal = try self.literalBytes(label, typeck.TY_SLICE_U8);
            description.val = try b.select(.u64, matches, literal.val, description.val);
            description.len = try b.select(.u64, matches, literal.len, description.len);
        }
        try self.extendVec(dest, description);
        try b.jump(done);
        b.switchToBlock(custom);
        try b.sealBlock(custom);
        try self.extendVec(dest, .{ .kind = .agg_ptr, .ty = try self.tctx.internString(self.gpa), .val = try b.bitAnd(value.val, try b.constU64(~io_tag_mask)) });
        try b.jump(done);
        b.switchToBlock(raw);
        try b.sealBlock(raw);
        try self.formatLiteral(dest, "os error ");
        try self.formatInteger(dest, .{ .kind = .scalar, .ty = typeck.TY_I64, .val = value.val }, "");
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return;
    }
    if (ty == typeck.TY_BOOL) {
        const yes = try self.literalBytes("true", typeck.TY_SLICE_U8);
        const no = try self.literalBytes("false", typeck.TY_SLICE_U8);
        return self.extendVec(dest, .{
            .kind = .slice,
            .ty = typeck.TY_SLICE_U8,
            .val = try self.b.select(.u64, value.val, yes.val, no.val),
            .len = try self.b.select(.u64, value.val, yes.len, no.len),
        });
    }
    if (self.tctx.types.items(.tag)[ty] == .generic_param) {
        const name = self.ws.interner.get(@fromBackingInt(@intCast(self.tctx.types.items(.a)[ty])));
        const messages: []const []const u8 = if (std.mem.eql(u8, name, "ParseIntError"))
            &.{ "cannot parse integer from empty string", "invalid digit found in string", "number too large to fit in target type", "number too small to fit in target type" }
        else if (std.mem.eql(u8, name, "ParseFloatError"))
            &.{ "cannot parse float from empty string", "invalid float literal" }
        else if (debug and self.tctx.layoutOf(ty).size == 0)
            return self.formatLiteral(dest, "...")
        else
            return error.UnsupportedConstruct;
        var text = try self.literalBytes(messages[0], typeck.TY_SLICE_U8);
        for (messages[1..], 1..) |msg, code| {
            const other = try self.literalBytes(msg, typeck.TY_SLICE_U8);
            const matches = try self.b.cmp(.cmp_eq, value.val, try self.b.constU64(code));
            text.val = try self.b.select(.u64, matches, other.val, text.val);
            text.len = try self.b.select(.u64, matches, other.len, text.len);
        }
        return self.extendVec(dest, text);
    }
    if (debug) return self.formatDerivedDebug(dest, value, ty);
    if (ty == typeck.TY_CHAR) return self.pushChar(dest, value.val);
    if (self.tctx.isInt(ty)) return self.formatInteger(dest, value, spec);
    if (self.tctx.isFloat(ty)) return self.formatFixed(dest, value.val, spec);
    if (ty == typeck.TY_STR or self.tctx.types.items(.tag)[ty] == .string_ty or
        (self.tctx.types.items(.tag)[ty] == .cow_ty and self.tctx.types.items(.a)[ty] == typeck.TY_STR))
        return self.extendVec(dest, value);
    if (self.tctx.structNameSym(ty) != null)
        return self.callFormatter(dest, value, try self.formatMethod(ty, "Display"));
    return error.UnsupportedConstruct;
}

pub fn callFormatter(self: *FnLowerer, dest: Val, value: Val, id: FnId) anyerror!void {
    const formatter = try self.tctx.internRef(self.gpa, try self.tctx.internString(self.gpa), true);
    const result = try self.emitPreEvaluatedCall(id, value, &.{.{ .kind = .scalar, .ty = formatter, .val = dest.val }});
    if (self.tctx.types.items(.tag)[result.ty] == .result_ty)
        try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, try self.b.load64(result.val, 0), try self.b.constU64(0)));
}

pub fn lowerFormat(self: *FnLowerer, args: []const NodeIndex, mode: enum { format, write, writeln }) anyerror!Val {
    const write = mode != .format;
    const index: usize = @intFromBool(write);
    if (args.len <= index and !(mode == .writeln and args.len == 1)) return error.UnsupportedConstruct;
    // Keep the writer's address for &mut self. Loading a fieldless enum
    // through the last reference would pass its discriminant as a pointer.
    const target: ?Val = if (!write) null else if (try self.lowerPlaceAddr(args[0], .mutable)) |lv|
        .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, lv.ty, true), .val = lv.ptr }
    else
        try self.lowerExpr(args[0]);
    const writer = if (target) |v| switch (self.tctx.types.items(.tag)[self.tctx.derefAll(v.ty)]) {
        .struct_ty, .enum_ty => v,
        else => try self.loadThroughRefs(v),
    } else null;
    // Only String and Vec<u8> can be formatted into directly. An io::Write
    // receiver owns its layout and must receive bytes through its methods.
    const direct: ?Val = if (writer) |w| switch (self.tctx.types.items(.tag)[w.ty]) {
        .string_ty => w,
        .vec_ty => switch (self.bufferElem(w.ty)) {
            typeck.TY_U8 => w,
            typeck.TY_ERROR => try self.inferVecReceiver(args[0], w, typeck.TY_U8),
            else => return error.UnsupportedConstruct,
        },
        else => null,
    } else null;
    const dest = direct orelse try self.newBuffer(try self.tctx.internString(self.gpa));
    if (args.len > index) try self.formatInto(dest, args[index..]);
    if (mode == .writeln) try self.formatLiteral(dest, "\n");
    const receiver = writer orelse return dest;
    if (direct != null) return self.formatOk();
    const bytes = try self.coerceToByteSlice(dest);
    return self.emitWriterAll(receiver, bytes, .formatted);
}

pub fn formatInto(self: *FnLowerer, dest: Val, args: []const NodeIndex) anyerror!void {
    const tok = self.ast().nodes.items(.main_tok)[args[0]];
    const tag = self.lexed().tokens.items(.tag)[tok];
    if (tag != .str_lit and tag != .raw_str_lit) return error.UnsupportedConstruct;
    const fmt = try lexer.unescapeStringLit(self.gpa, self.tokSlice(tok), tag);
    defer self.gpa.free(fmt);
    // Named arguments are bindings, not assignments. Evaluate each expression
    // once in source order even when a field is repeated or reordered.
    const values = try self.gpa.alloc(struct { name: SymId, value: Val }, args.len - 1);
    defer self.gpa.free(values);
    for (args[1..], values) |node, *entry| {
        const nodes = self.ast().nodes;
        if (nodes.items(.tag)[node] == .expr_assign) {
            if (self.lexed().tokens.items(.tag)[nodes.items(.main_tok)[node]] != .eq) return error.UnsupportedConstruct;
            entry.name = try self.localPathSym(nodes.items(.lhs)[node]);
            if (entry.name == .empty) return error.UnsupportedConstruct;
            entry.value = try self.lowerExpr(nodes.items(.rhs)[node]);
        } else {
            entry.* = .{ .name = .empty, .value = try self.lowerExpr(node) };
        }
    }
    var pos: usize = 0;
    var start: usize = 0;
    while (start < fmt.len) {
        var open = start;
        while (open < fmt.len and fmt[open] != '{' and fmt[open] != '}') open += 1;
        if (open == fmt.len) break;
        try self.formatLiteral(dest, fmt[start..open]);
        if (open + 1 < fmt.len and fmt[open + 1] == fmt[open]) {
            try self.formatLiteral(dest, fmt[open..][0..1]);
            start = open + 2;
            continue;
        }
        if (fmt[open] != '{') return error.UnsupportedConstruct;
        const close = std.mem.indexOfScalarPos(u8, fmt, open + 1, '}') orelse return error.UnsupportedConstruct;
        const field = fmt[open + 1 .. close];
        const split = std.mem.indexOfScalar(u8, field, ':') orelse field.len;
        const arg = if (split == 0) blk: {
            if (pos >= values.len or values[pos].name != .empty) return error.UnsupportedConstruct;
            pos += 1;
            break :blk values[pos - 1].value;
        } else blk: {
            const sym = try self.ws.interner.intern(self.gpa, field[0..split]);
            for (values) |entry| if (entry.name == sym) break :blk entry.value;
            if (self.lookupLocal(sym)) |loc| break :blk try self.readLocal(loc);
            if (self.subst.lookupConst(sym)) |val| break :blk Val{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(val) };
            break :blk try self.lowerConstItem(self.lookupScopedConst(sym) orelse return error.UnsupportedConstruct);
        };
        try self.formatValue(dest, arg, if (split < field.len) field[split + 1 ..] else "");
        start = close + 1;
    }
    try self.formatLiteral(dest, fmt[start..]);
}

pub fn lowerMacroExpr(self: *FnLowerer, macro_node: NodeIndex, start: u32, end: u32, hint_ty: TypeId) anyerror!Val {
    var bang = start;
    while (bang < end and self.lexed().tokens.items(.tag)[bang] != .bang) bang += 1;
    if (bang == start or bang + 3 > end) return error.UnsupportedConstruct;
    const name = self.tokSlice(bang - 1);
    const first = bang + 2;
    const limit = end - 1;
    const eql = std.mem.eql;
    if (eql(u8, name, "offset_of")) {
        const tags = self.lexed().tokens.items(.tag);
        const stop = if (limit > first and tags[limit - 1] == .comma) limit - 1 else limit;
        // Only the type can contain nested commas. The field path cannot.
        var field_tok = stop;
        while (field_tok > first and tags[field_tok - 1] != .comma) field_tok -= 1;
        if (field_tok <= first + 1 or field_tok == stop) return error.UnsupportedConstruct;
        var ty = try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, self.file_id, first, field_tok - 1, &self.localSubst());
        var offset: u64 = 0;
        while (true) {
            var parts = std.mem.splitScalar(u8, self.tokSlice(field_tok), '.');
            while (parts.next()) |part| {
                ty = self.tctx.resolveType(ty);
                if (ty == typeck.TY_ERROR or ty >= self.tctx.types.len or self.tctx.derefType(ty) != ty)
                    return error.UnsupportedConstruct;
                _ = self.tctx.layoutOf(ty);
                const field = if (tags[field_tok] == .int_lit or tags[field_tok] == .float_lit) blk: {
                    const idx = std.fmt.parseInt(u32, part, 10) catch return error.UnsupportedConstruct;
                    break :blk self.tupleField(ty, idx) orelse self.tctx.lookupStructFieldByIndex(ty, idx) orelse return error.UnsupportedConstruct;
                } else self.tctx.lookupStructField(ty, try self.ws.interner.intern(self.gpa, part)) orelse return error.UnsupportedConstruct;
                offset += field.offset;
                ty = field.ty;
            }
            if (field_tok + 1 == stop) break;
            if (field_tok + 2 >= stop or tags[field_tok + 1] != .dot) return error.UnsupportedConstruct;
            field_tok += 2;
        }
        return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(offset) };
    }
    if (eql(u8, name, "env")) {
        const tags = self.lexed().tokens.items(.tag);
        const stop = if (limit > first and tags[limit - 1] == .comma) limit - 1 else limit;
        if (stop != first + 1 and stop != first + 3) return error.UnsupportedConstruct;
        if (tags[first] != .str_lit and tags[first] != .raw_str_lit) return error.UnsupportedConstruct;
        if (stop == first + 3 and (tags[first + 1] != .comma or
            (tags[first + 2] != .str_lit and tags[first + 2] != .raw_str_lit))) return error.UnsupportedConstruct;
        const key = try lexer.unescapeStringLit(self.gpa, self.tokSlice(first), tags[first]);
        defer self.gpa.free(key);
        if (std.mem.indexOfScalar(u8, key, 0) != null) return error.UnsupportedConstruct;
        const terminated = try self.gpa.dupeSentinel(u8, key, 0);
        defer self.gpa.free(terminated);
        return self.literalBytes(root.workspace.envVar(terminated.ptr) orelse "", try self.tctx.internRef(self.gpa, typeck.TY_STR, false));
    }
    if (eql(u8, name, "panic") or eql(u8, name, "unreachable") or eql(u8, name, "todo")) {
        try self.emitTrap(101);
        return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    }
    if (eql(u8, name, "cfg")) {
        if (first == limit) return error.UnsupportedConstruct;
        const tokens = &self.lexed().tokens;
        const enabled = macro.evalCfgTokens(&.{ .is_test = self.ws.include_tests }, self.src(), tokens.items(.tag), tokens.items(.start), tokens.items(.len), first, limit);
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(@intFromBool(enabled)) };
    }
    if (eql(u8, name, "matches")) {
        var mp = try parser.parseMatchesFromTokens(self.gpa, self.src(), &self.lexed().tokens, first, limit, &self.ast().cfg_env);
        defer mp.deinit(self.gpa);
        if (mp.ast.summary.error_count != 0) return error.UnsupportedConstruct;
        try self.out.macro_asts.ensureUnusedCapacity(self.gpa, 1);
        const tree = try self.gpa.create(parser.Ast);
        tree.* = mp.ast;
        mp.ast = .{};
        self.out.macro_asts.appendAssumeCapacity(tree);
        const saved = self.macro_ast;
        self.macro_ast = tree;
        defer self.macro_ast = saved;

        const scrut = try self.lowerExpr(mp.expr);
        const pcond = try self.emitPatCondition(mp.pat, scrut);
        if (mp.guard == parser.null_node) {
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = pcond orelse try self.b.constU64(1) };
        }
        const g_blk = try self.b.createBlock();
        const d_blk = try self.b.createBlock();
        const res_v = self.allocVarId();
        try self.b.writeVar(res_v, self.b.current_block, try self.b.constU64(0));
        if (pcond) |pc| {
            try self.b.branch(pc, g_blk, d_blk);
        } else {
            try self.b.jump(g_blk);
        }
        self.b.switchToBlock(g_blk);
        try self.b.sealBlock(g_blk);
        const saved_loc = self.locals.items.len;
        try self.bindPattern(mp.pat, scrut, scrut.ty);
        const gv = try self.toScalar(try self.lowerExprWithHint(mp.guard, typeck.TY_BOOL));
        self.locals.shrinkRetainingCapacity(saved_loc);
        try self.b.writeVar(res_v, self.b.current_block, gv);
        try self.b.jump(d_blk);
        self.b.switchToBlock(d_blk);
        try self.b.sealBlock(d_blk);
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.readVar(res_v, d_blk) };
    }
    if (eql(u8, name, "addr_of") or eql(u8, name, "addr_of_mut")) {
        const is_mut = eql(u8, name, "addr_of_mut");
        var parsed = try parser.parseExprsFromTokens(self.gpa, self.src(), &self.lexed().tokens, first, limit, &self.ast().cfg_env);
        defer parsed.deinit(self.gpa);
        if (parsed.ast.summary.error_count != 0 or parsed.args.items.len != 1) return error.UnsupportedConstruct;
        try self.out.macro_asts.ensureUnusedCapacity(self.gpa, 1);
        const tree = try self.gpa.create(parser.Ast);
        tree.* = parsed.ast;
        parsed.ast = .{};
        self.out.macro_asts.appendAssumeCapacity(tree);
        const saved = self.macro_ast;
        self.macro_ast = tree;
        defer self.macro_ast = saved;
        const target = parsed.args.items[0];
        if (try self.lowerPlaceAddr(target, if (is_mut) .mutable else .shared)) |lv| {
            return .{ .kind = .scalar, .ty = try self.tctx.internPtr(self.gpa, lv.ty, is_mut), .val = lv.ptr };
        }
        const v = try self.lowerExpr(target);
        if (v.kind == .agg_ptr) {
            return .{ .kind = .scalar, .ty = try self.tctx.internPtr(self.gpa, v.ty, is_mut), .val = v.val };
        }
        const layout = self.tctx.layoutOf(v.ty);
        const slot = try self.emitEntryAlloca(@max(layout.size, 1), @max(layout.@"align", 1));
        try self.emitStoreTyped(slot, 0, v.ty, v);
        return .{ .kind = .scalar, .ty = try self.tctx.internPtr(self.gpa, v.ty, is_mut), .val = slot };
    }
    if (eql(u8, name, "asm") and first < limit) {
        const ttag = self.lexed().tokens.items(.tag)[first];
        if (ttag == .str_lit or ttag == .raw_str_lit) {
            const tmpl = try lexer.unescapeStringLit(self.gpa, self.tokSlice(first), ttag);
            defer self.gpa.free(tmpl);
            var i: usize = 0;
            var only_comments = true;
            while (i < tmpl.len) {
                if (std.ascii.isWhitespace(tmpl[i])) {
                    i += 1;
                } else if (i + 1 < tmpl.len and tmpl[i] == '/' and tmpl[i + 1] == '*') {
                    i += 2;
                    const close_pos = std.mem.indexOfPos(u8, tmpl, i, "*/") orelse {
                        only_comments = false;
                        break;
                    };
                    i = close_pos + 2;
                } else {
                    only_comments = false;
                    break;
                }
            }
            if (only_comments) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
    }
    const assertion = if (std.mem.startsWith(u8, name, "debug_")) name[6..] else name;
    const plain = eql(u8, assertion, "assert");
    const ne = eql(u8, assertion, "assert_ne");
    const vector = eql(u8, name, "vec");
    const write = eql(u8, name, "write") or eql(u8, name, "writeln");
    const stderr = eql(u8, name, "eprint") or eql(u8, name, "eprintln") or eql(u8, name, "eprintln_locked");
    const print = stderr or eql(u8, name, "print") or eql(u8, name, "println");
    const bail = eql(u8, name, "bail");
    const ensure = eql(u8, name, "ensure");
    const anyhow = macro.isAnyhowMacro(name);
    const format = eql(u8, name, "format") or eql(u8, name, "format_args");
    if (!anyhow and !print and !write and !format and !vector and !plain and !ne and !eql(u8, assertion, "assert_eq")) {
        if (macro.MacroImport.preserveCall("log", name)) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        self.noteError("UnexpandedMacro", name, macro_node, "unexpanded macro");
        if (!self.opts.json_errors and self.opts.collect_errors <= 1) std.debug.print("  -> unexpanded macro: {s}! in {s}\n", .{ name, self.ws.interner.get(self.ws.files.items(.path)[self.file_id]) });
        return error.UnsupportedConstruct;
    }

    var parsed = try parser.parseExprsFromTokens(self.gpa, self.src(), &self.lexed().tokens, first, limit, &self.ast().cfg_env);
    defer parsed.deinit(self.gpa);
    const args = parsed.args.items;
    if (parsed.ast.summary.error_count != 0 or (parsed.is_repeat and (!vector or args.len != 2))) return error.UnsupportedConstruct;
    // A closure's body may be lowered later, after the macro call has returned.
    try self.out.macro_asts.ensureUnusedCapacity(self.gpa, 1);
    const tree = try self.gpa.create(parser.Ast);
    tree.* = parsed.ast;
    parsed.ast = .{};
    self.out.macro_asts.appendAssumeCapacity(tree);
    const saved = self.macro_ast;
    self.macro_ast = tree;
    defer self.macro_ast = saved;

    if (anyhow) {
        if (args.len == 0) return error.UnsupportedConstruct;
        const success: ?BlockId = if (ensure) blk: {
            const condition = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_BOOL));
            const pass = try self.b.createBlock();
            const fail = try self.b.createBlock();
            try self.b.branch(condition, pass, fail);
            self.b.switchToBlock(fail);
            try self.b.sealBlock(fail);
            break :blk pass;
        } else null;
        const message = if (ensure) args[1..] else args;
        const tokens = self.lexed().tokens;
        const value = if (message.len == 0) blk: {
            const buf = try self.newBuffer(try self.tctx.internString(self.gpa));
            try self.formatLiteral(buf, "Condition failed: `");
            const last = if (tokens.items(.tag)[limit - 1] == .comma) limit - 2 else limit - 1;
            const starts = tokens.items(.start);
            try self.formatLiteral(buf, self.src()[starts[first] .. starts[last] + tokens.items(.len)[last]]);
            try self.formatLiteral(buf, "`");
            break :blk buf;
        } else blk: {
            const tag = tokens.items(.tag)[tree.nodes.items(.main_tok)[message[0]]];
            if (message.len == 1 and tag != .str_lit and tag != .raw_str_lit)
                break :blk try self.lowerExpr(message[0]);
            break :blk try self.lowerFormat(message, .format);
        };
        const failure = try self.eraseError(value, try self.tctx.internAnyhowError(self.gpa, self.ws));
        if (!bail and !ensure) return failure;
        try self.emitReturnVal(try self.emitResultErr(failure, self.abi.ret_ty));
        if (success) |pass| {
            self.b.switchToBlock(pass);
            try self.b.sealBlock(pass);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    }
    if (print) {
        const buf = if (args.len == 0) try self.newBuffer(try self.tctx.internString(self.gpa)) else try self.lowerFormat(args, .format);
        if (!eql(u8, name, "print") and !eql(u8, name, "eprint")) try self.formatLiteral(buf, "\n");
        const data = try self.coerceToByteSlice(buf);
        const result = try self.emitEntryAlloca(16, 8);
        _ = try self.b.call(try self.helper(.fd_write_all), .void, &.{ result, try self.b.constU64(if (stderr) 2 else 1), data.val, data.len });
        try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, try self.b.load64(result, 0), try self.b.constU64(0)));
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    if (write) return self.lowerFormat(args, if (eql(u8, name, "writeln")) .writeln else .write);
    if (format) return self.lowerFormat(args, .format);
    if (vector) {
        const elem_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .vec_ty)
            self.tctx.types.items(.a)[hint_ty]
        else
            self.tctx.sliceElemType(hint_ty) orelse typeck.TY_ERROR;
        if (args.len == 0) return self.newVec(elem_hint);
        const value = try self.lowerExprWithHint(args[0], elem_hint);
        const elem = if (elem_hint == typeck.TY_ERROR) value.ty else elem_hint;
        const vec = try self.newVec(elem);
        if (parsed.is_repeat) {
            const count = try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_USIZE));
            _ = try self.reserveVec(vec, elem, count);
            if (value.kind == .scalar) {
                const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
                const base_ptr = try self.b.load64(vec.val, 0);
                const iv = self.allocVarId();
                try self.b.writeVar(iv, self.b.current_block, try self.b.constU64(0));
                const header = try self.b.createBlock();
                const body = try self.b.createBlock();
                const done = try self.b.createBlock();
                try self.b.jump(header);
                self.b.switchToBlock(header);
                const cur = try self.b.readVar(iv, header);
                try self.b.branch(try self.b.cmp(.cmp_ult, cur, count), body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                try self.emitStoreTyped(try self.b.gep(base_ptr, cur, stride), 0, elem, value);
                try self.b.writeVar(iv, self.b.current_block, try self.b.add(cur, try self.b.constU64(1)));
                try self.b.jump(header);
                try self.b.sealBlock(header);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
                try self.b.store64(vec.val, count, 8);
            } else {
                const header = try self.b.createBlock();
                const body = try self.b.createBlock();
                const done = try self.b.createBlock();
                try self.b.jump(header);
                self.b.switchToBlock(header);
                try self.b.branch(try self.b.cmp(.cmp_ult, try self.b.load64(vec.val, 8), count), body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                try self.pushVec(vec, try self.emitDeepClone(value, elem));
                try self.b.jump(header);
                try self.b.sealBlock(header);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
            }
        } else {
            try self.pushVec(vec, value);
            for (args[1..]) |arg| try self.pushVec(vec, try self.lowerExprWithHint(arg, elem));
        }
        return vec;
    }
    if (args.len == 0 or (!plain and args.len < 2)) return error.UnsupportedConstruct;
    const left = try self.lowerExpr(args[0]);
    const right = if (plain) left else try self.lowerExprWithHint(args[1], left.ty);
    const cond = if (plain) try self.toScalar(left) else try self.emitGenericEq(left, right);
    try self.emitBoundsCheck(try self.b.cmp(if (ne) .cmp_eq else .cmp_ne, cond, try self.b.constU64(0)));
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

fn lowerBorrowDeref(self: *FnLowerer, input: Val, hint_ty: TypeId) !Val {
    var cur = input;
    while (cur.ty < self.tctx.types.len) {
        const tag = self.tctx.types.items(.tag)[cur.ty];
        if (tag != .ref_imm and tag != .ref_mut) break;
        const inner = self.tctx.resolveType(self.tctx.types.items(.a)[cur.ty]);
        if (hint_ty != typeck.TY_ERROR and self.tctx.resolveType(hint_ty) == cur.ty) break;
        if (inner >= self.tctx.types.len) break;
        switch (self.tctx.types.items(.tag)[inner]) {
            .ref_imm, .ref_mut => cur = try self.emitLoadTyped(try self.toScalar(cur), 0, inner),
            .box_ty => {
                const box_inner = self.tctx.resolveType(self.tctx.types.items(.a)[inner]);
                if (box_inner >= self.tctx.types.len or self.tctx.types.items(.tag)[box_inner] == .cell_ty) break;
                var loaded = try self.emitLoadTyped(try self.toScalar(cur), 0, inner);
                loaded.ty = try self.tctx.internRef(self.gpa, box_inner, false);
                cur = loaded;
            },
            else => break,
        }
    }
    return cur;
}

test {
    _ = @import("swarm3_tests.zig");
}

test "generic Borrow collects references from slices of references and boxes" {
    const source =
        \\use std::borrow::Borrow;
        \\struct S { x: i32, y: i32 }
        \\fn addr(h: &&S) -> usize {
        \\    let borrowed: &S = h.borrow();
        \\    borrowed as *const S as usize
        \\}
        \\#[inline(never)]
        \\fn sum_refs(items: &[&S]) -> i32 { items[0].x + items[1].y }
        \\fn read<H: Borrow<S>>(slice: &[H]) -> i32 {
        \\    let v = slice.iter().map(|h| h.borrow()).collect::<Vec<&S>>();
        \\    sum_refs(&v)
        \\}
        \\#[test] fn check() {
        \\    let a = S { x: 11, y: 17 };
        \\    let b = S { x: 23, y: 31 };
        \\    let refs = [&a, &b];
        \\    assert_eq!(addr(&refs[0]), &a as *const S as usize);
        \\    assert_eq!(read(&refs), 42);
        \\    let boxes = [Box::new(b), Box::new(a)];
        \\    assert_eq!(read(&boxes), 40);
        \\}
    ;
    try runCheck("borrow_slice", source);
}

test "raw pointers compare addresses before metadata without reading pointees" {
    try runCheck("raw_pointer_comparison",
        \\#[test] fn check() {
        \\    let bytes = [97u8, 0, 97];
        \\    let start = bytes.as_ptr();
        \\    let end = unsafe { start.add(1) };
        \\    assert!(start < end);
        \\    assert!(start <= end);
        \\    assert!(end > start);
        \\    assert!(!(start >= end));
        \\    assert!(start == start);
        \\    assert!(start != end);
        \\    let first = &bytes[0..1] as *const [u8];
        \\    let last = &bytes[2..3] as *const [u8];
        \\    let both = &bytes[0..2] as *const [u8];
        \\    assert!(first != last);
        \\    assert!(!(first == last));
        \\    assert!(first < both);
        \\    assert!(first != both);
        \\    assert!(both < last);
        \\}
    );
}

test "labeled continue from inner while rechecks outer while condition" {
    try runCheck("labeled_continue",
        \\#[test] fn check() {
        \\    let mut i = 0;
        \\    let mut visits = 0;
        \\    'outer: while i < 3 {
        \\        i += 1;
        \\        let mut j = 0;
        \\        while j < 2 {
        \\            j += 1;
        \\            visits += 1;
        \\            continue 'outer;
        \\        }
        \\        visits += 10;
        \\    }
        \\    assert_eq!(visits, 3);
        \\}
    );
}

test "labeled continue from nested slice iterators" {
    try runCheck("labeled_iter_continue",
        \\#[test] fn check() {
        \\    let slice: &[i32] = &[1, 2, 3];
        \\    let inner: &[i32] = &[1, 3];
        \\    let mut sum = 0;
        \\    'outer: for x in slice.iter() {
        \\        for y in inner.iter() {
        \\            if *x == *y { continue 'outer; }
        \\        }
        \\        sum += *x;
        \\    }
        \\    assert_eq!(sum, 2);
        \\}
    );
}

fn runCheck(name: []const u8, source: []const u8) !void {
    const jit = @import("../../codegen/jit.zig");
    const arm = @import("../../codegen/aarch64.zig");
    const opt = @import("../../ir/opt.zig");
    const gpa = std.testing.allocator;
    var ws = try root.workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, name, source, .{ .include_tests = true });
    defer ws.deinit(gpa);
    var res = try root.resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try root.typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var out = try root.lowerWorkspace(gpa, &ws, &res, &tc, .{
        .test_mode = true,
        .test_filter = "check",
        .test_panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
    });
    defer out.deinit(gpa);
    try std.testing.expectEqual(1, out.test_fns.items.len);
    _ = try opt.optimizeModule(gpa, &out.module);
    try opt.validateModule(gpa, &out.module);
    var compiled = try arm.compileModule(gpa, &out.module, .native);
    defer compiled.deinit(gpa);
    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    try std.testing.expect(try arena.callTestWithTimeout(out.test_fns.items[0].fn_id, 5000) == .passed);
}

test "live regression Arc<dyn SubTrait> default method borrows the original descriptor" {
    try runCheck("arc_iter_borrow",
        \\use std::sync::Arc;
        \\struct Iter<'a, T> { owner: &'a T }
        \\trait Base {
        \\    fn value(&self) -> usize;
        \\    fn iter(&self) -> Result<Iter<'_, Self>, usize> where Self: Sized {
        \\        Ok(Iter { owner: self })
        \\    }
        \\}
        \\trait SubTrait: Base {}
        \\struct Source { n: usize }
        \\impl Base for Source { fn value(&self) -> usize { self.n } }
        \\impl SubTrait for Source {}
        \\impl Base for Arc<dyn SubTrait> {
        \\    fn value(&self) -> usize { (**self).value() }
        \\}
        \\impl<'a, T: Base> Iter<'a, T> {
        \\    fn next(&mut self) -> Option<usize> { Some(self.owner.value()) }
        \\}
        \\struct Outer<'a>(Iter<'a, Arc<dyn SubTrait>>);
        \\struct Core { source: Arc<dyn SubTrait> }
        \\fn make(core: &Core) -> Outer<'_> { Outer(core.source.iter().unwrap()) }
        \\fn dirty_stack(i: usize) -> u64 {
        \\    let words = [0x5555555555555555u64; 128];
        \\    words[i]
        \\}
        \\#[test] fn check() {
        \\    let source: Arc<dyn SubTrait> = Arc::new(Source { n: 42 });
        \\    let core = Core { source };
        \\    let mut outer = make(&core);
        \\    assert_eq!(dirty_stack(17), 0x5555555555555555u64);
        \\    assert_eq!(outer.0.next().unwrap(), 42usize);
        \\}
    );
}

test "live regression Option<u64> field receives a clean inferred Some payload" {
    try runCheck("option_payload",
        \\struct Core { line_number: Option<u64> }
        \\fn dirty_stack(i: usize) -> u64 {
        \\    let words = [0x5555555555555555u64; 128];
        \\    words[i]
        \\}
        \\fn make(flag: bool) -> Core {
        \\    let n = if flag { Some(1) } else { None };
        \\    Core { line_number: n }
        \\}
        \\#[test] fn check() {
        \\    assert_eq!(dirty_stack(17), 0x5555555555555555u64);
        \\    let core = make(true);
        \\    assert_eq!(core.line_number.unwrap(), 1u64);
        \\}
    );
}

test "live regression tuple field into Vec preserves length and first byte" {
    try runCheck("tuple_into_vec",
        \\use std::ops::Deref;
        \\struct Inner(Vec<u8>);
        \\impl Deref for Inner {
        \\    type Target = Vec<u8>;
        \\    fn deref(&self) -> &Self::Target { &self.0 }
        \\}
        \\impl From<Inner> for Vec<u8> {
        \\    fn from(inner: Inner) -> Self { inner.0 }
        \\}
        \\struct Separator(Inner);
        \\impl Separator {
        \\    fn into_bytes(self) -> Vec<u8> { self.0.into() }
        \\}
        \\#[test] fn check() {
        \\    let v = Separator(Inner(vec![b':'])).into_bytes();
        \\    assert_eq!(v.len(), 1usize);
        \\    assert_eq!(v[0], b':');
        \\}
    );
}

// One process key, one zeroed static arena per pthread. Encode key + 1
// because pthread_key_create may return zero. All ones means initializing.
fn localArena(self: *FnLowerer) !ValueId {
    const b = &self.b;
    const slot = try b.globalAddr(@import("../runtime_helpers.zig").LOCAL_KEY_OFF);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const busy = try b.constU64(std.math.maxInt(u64));
    const scratch = try self.emitEntryAlloca(8, 8);
    const retry = try b.createBlock();
    const check = try b.createBlock();
    const init = try b.createBlock();
    const ready = try b.createBlock();
    const alloc = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(retry);
    b.switchToBlock(retry);
    const prior = try b.atomicCas(.u64, slot, zero, busy);
    try b.branch(try b.cmp(.cmp_eq, prior, zero), init, check);
    b.switchToBlock(check);
    try b.sealBlock(check);
    try b.branch(try b.cmp(.cmp_eq, prior, busy), retry, ready);
    try b.sealBlock(retry);
    b.switchToBlock(init);
    try b.sealBlock(init);
    try b.store64(scratch, zero, 0);
    const create = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_key_create"));
    const free = try b.externAddr(try self.out.module.internExternSym(self.gpa, "free"));
    const rc = try b.callIndirect(create, .u64, &.{ scratch, free });
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, rc, zero));
    try b.atomicStore(.u64, slot, try b.add(try b.load64(scratch, 0), one));
    try b.jump(ready);
    b.switchToBlock(ready);
    try b.sealBlock(ready);
    const key = try b.sub(try b.atomicLoad(.u64, slot), one);
    const get = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_getspecific"));
    const ptr = try b.callIndirect(get, .ptr, &.{key});
    try b.store64(scratch, ptr, 0);
    try b.branch(try b.cmp(.cmp_eq, ptr, zero), alloc, done);
    b.switchToBlock(alloc);
    try b.sealBlock(alloc);
    const calloc = try b.externAddr(try self.out.module.internExternSym(self.gpa, "calloc"));
    const arena = try b.callIndirect(calloc, .ptr, &.{ one, try b.constU64(LoweredModule.static_capacity) });
    try self.emitBoundsCheck(try b.cmp(.cmp_ne, arena, zero));
    const set = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_setspecific"));
    const status = try b.callIndirect(set, .u64, &.{ key, arena });
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, status, zero));
    try b.store64(scratch, arena, 0);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return b.load64(scratch, 0);
}
