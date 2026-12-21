const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const parser = root.parser;
const typeck = root.typeck;
const SymId = root.SymId;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const FnLowerer = root.FnLowerer;
const PathSegs = FnLowerer.PathSegs;
const pushNodeChildren = root.pushNodeChildren;
const inferIntLitType = root.inferIntLitType;
const resolveLowerTypeInAst = root.resolveLowerTypeInAst;
const inferUses = @import("infer_uses.zig").inferUses;
const wildcardPointerMutability = @import("casts.zig").wildcardPointerMutability;

/// Scans subsequent assignments and unwrap defaults to infer `Option<T>`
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
                                const etys = try self.gpa.alloc(TypeId, elems.len);
                                defer self.gpa.free(etys);
                                // A branch-local binding may be an aggregate. Leave unknown
                                // fields open for refineAggregate at the assignment.
                                for (elems, 0..) |elem, i| {
                                    etys[i] = try self.hintReceiverType(elem, stmts, n) orelse typeck.TY_ERROR;
                                }
                                const tup_ty = try self.tctx.internTuple(self.gpa, etys);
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
        if (tags[n] == .expr_method_call) {
            const mname = self.tokSlice(a.nodes.items(.main_tok)[n]);
            const margs = a.methodCallArgs(n);
            // Option::take preserves the payload type of the original local.
            const recv = lhss[n];
            const source = if (recv != parser.null_node and tags[recv] == .expr_method_call and
                std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[recv]), "take") and
                a.methodCallArgs(recv).len == 0) lhss[recv] else recv;
            if (std.mem.eql(u8, mname, "unwrap_or") and margs.len == 1 and try self.localPathSym(source) == var_sym) {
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
                if (tags[field] == .expr_unary and self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[field]] == .amp) {
                    const inner = a.nodes.items(.lhs)[field];
                    if (tags[inner] == .expr_array or tags[inner] == .expr_array_repeat) return true;
                }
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
            if (path.len == 1 and std.mem.eql(u8, self.tokSlice(path.toks[0]), "Ok") and a.callArgs(node).len == 1)
                return self.needsLocalHint(a.callArgs(node)[0]);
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
            if (a.method_turbofish.get(node) == null) {
                // A raw pointer conversion may leave its pointee unconstrained.
                if (self.lookupLocal(try self.localPathSym(a.nodes.items(.lhs)[node]))) |recv| {
                    if (@import("../traits/mono.zig").isRawPointer(self.tctx, recv.ty) and
                        @import("../call/registry.zig").operation(method) == .cast) return true;
                }
                if (try self.hintReceiverType(node, &.{}, node)) |ret| {
                    if (ret < self.tctx.types.len and self.tctx.types.items(.tag)[ret] == .result_ty and
                        FnLowerer.typeHasParam(self.tctx, self.tctx.types.items(.a)[ret])) return true;
                }
            }
            if (std.mem.eql(u8, method, "into_iter") or std.mem.eql(u8, method, "context") or std.mem.eql(u8, method, "with_context") or
                std.mem.eql(u8, method, "map_err") or std.mem.eql(u8, method, "ok") or std.mem.eql(u8, method, "ok_or") or std.mem.eql(u8, method, "ok_or_else"))
                return self.needsLocalHint(a.nodes.items(.lhs)[node]);
            break :blk method;
        },
        else => return false,
    };
    for ([_][]const u8{ "from_fn", "collect", "try_into", "default", "new", "with_capacity", "unwrap", "unwrap_or_default", "expect", "parse" }) |candidate| {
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
        // A destructuring let can pass a borrowed literal array straight
        // to a typed parameter. Fix its stride before building the tuple.
        for (stmts, 0..) |stmt, i| {
            if (tags[stmt] != .stmt_let) continue;
            const info = a.letInfo(stmt);
            if (tags[info.pat] == .pat_ident and try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, info.pat) == var_sym) break;
            if (tags[info.pat] != .pat_tuple or try self.localPathSym(info.init_expr) != var_sym) continue;
            const parts = a.extra_data.items[lhss[info.pat]..rhss[info.pat]];
            if (parts.len != fields.len) continue;
            for (parts, fields, hints) |part, field, *hint| {
                if (hint.* != typeck.TY_ERROR or tags[part] != .pat_ident or tags[field] != .expr_unary or
                    self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[field]] != .amp) continue;
                const inner = lhss[field];
                if (tags[inner] != .expr_array and tags[inner] != .expr_array_repeat) continue;
                const sym = try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, part);
                if (sym != .empty) hint.* = try self.inferLocalInitHint(sym, inner, stmts[i + 1 ..]) orelse continue;
            }
        }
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
            if (self.macro_ast == null and self.tctx.checked_literals.contains(.{ .file = self.file_id, .node = value })) continue;
            const unsuffixed = switch (@import("../../check/literal.zig").classifyToken(self.lexed().tokens.items(.tag)[tok], raw)) {
                .integer, .float => true,
                .string, .unknown, .concrete => false,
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
        if (path.len == 1 and std.mem.eql(u8, self.tokSlice(path.toks[0]), "Ok") and a.callArgs(init_node).len == 1) {
            const payload = a.callArgs(init_node)[0];
            if (tags[payload] != .expr_call or tags[lhss[payload]] != .expr_path) return null;
            const inner = lhss[payload];
            const ctor = self.collectPathSegments(lhss[inner], rhss[inner]);
            if (ctor.len < 2 or ctor.toks[ctor.len - 2] + 2 != ctor.toks[ctor.len - 1] or
                !std.mem.eql(u8, self.tokSlice(ctor.toks[ctor.len - 2]), "Vec")) return null;
            const method = self.tokSlice(ctor.toks[ctor.len - 1]);
            if (std.mem.eql(u8, method, "new") or std.mem.eql(u8, method, "with_capacity"))
                return self.inferLocalUses(var_sym, .result_vec, stmts, &.{});
            return null;
        }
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

pub const LocalHintKind = enum { result_vec, vector, set, map, integer, array, empty_array, once, push_arg, other };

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
        .expr_try => {
            const ty = try self.hintReceiverType(lhs[node], stmts, use_node) orelse return null;
            const tag = self.tctx.types.items(.tag)[ty];
            if (tag == .result_ty or tag == .option_ty) return self.tctx.types.items(.a)[ty];
            return null;
        },
        .expr_literal => {
            if (self.macro_ast == null) if (self.tctx.checked_literals.get(.{ .file = self.file_id, .node = node })) |t| return t;
            return switch (@import("../../check/literal.zig").classifyToken(self.lexed().tokens.items(.tag)[main[node]], self.tokSlice(main[node]))) {
                .concrete => |t| t,
                .string => try self.tctx.internRef(self.gpa, typeck.TY_STR, false),
                .float => typeck.TY_F64,
                .integer, .unknown => null,
            };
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
            if (path.len == 1 and std.mem.eql(u8, self.tokSlice(path.toks[0]), "Some") and a.callArgs(node).len == 1) {
                const inner = try self.hintReceiverType(a.callArgs(node)[0], stmts, use_node) orelse return null;
                return try self.tctx.internOption(self.gpa, inner);
            }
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

// A loop binding may first constrain a collection after its initializer.
// Only refine a receiver in place when its existing storage layout is fixed.
pub fn refinePushReceiver(self: *FnLowerer, node: NodeIndex, recv: NodeIndex) !void {
    const args = self.ast().methodCallArgs(node);
    if (args.len != 1) return;
    const receiver = try self.localPathSym(recv);
    if (receiver == .empty) return;
    const index = self.localIndex(receiver) orelse return;
    const ty = self.locals.items[index].ty;
    const tc = self.tctx;
    if (tc.types.items(.tag)[ty] != .struct_ty) return;
    const sid = tc.types.items(.a)[ty];
    const item = tc.structs.items(.item_id)[sid];
    if (item == root.NONE or tc.item_to_type.get(item) != ty) return;
    const fi = self.res.items.items(.file_id)[item];
    const params = try typeck.extractItemGenericParams(self.gpa, self.ws, fi, self.res.items.items(.ast_node)[item]);
    var key = typeck.GenericTypeKey{ .item_id = item };
    if (params.len == 0 or params.len > key.type_args.len) return;
    const method = self.lookupReceiverMethod(ty, tc.structs.items(.name)[sid], try self.ws.interner.intern(self.gpa, "push")) orelse return;
    const sig = tc.fn_sigs.get(method) orelse return;
    const inputs = tc.fnSigParams(sig);
    if (inputs.len != 2 or !inputs[0].is_self) return;
    const formal = inputs[1].ty;
    if (tc.types.items(.tag)[formal] != .generic_param) return;
    const ctx: FnLowerer.InferenceContext = .{ .macro_ast = self.macro_ast, .self_ty = self.self_ty, .subst = self.subst, .use_aliases = self.use_aliases };
    var bindings: std.ArrayListUnmanaged(FnLowerer.InferredBinding) = .empty;
    defer bindings.deinit(self.gpa);
    const actual = try self.inferAstExprType(self.file_id, args[0], &ctx, &bindings);
    if (FnLowerer.typeHasUnknown(tc, actual) or FnLowerer.typeHasParam(tc, actual)) return;
    const slot = FnLowerer.genericIndex(params, @fromBackingInt(@intCast(tc.types.items(.a)[formal]))) orelse return;
    // Keep independent parameters in the representation used by new().
    const original = tc.structs.items(.subst)[sid];
    for (0..params.len) |i| {
        if (params.is_const[i]) return;
        key.type_args[i] = if (i == slot) actual else original.lookup(params.syms[i]) orelse try tc.internGenericParam(self.gpa, params.syms[i]);
    }
    const concrete = try self.inferredStructType(ty, params, key);
    if (!std.meta.eql(tc.layoutOf(ty), tc.layoutOf(concrete))) return;
    for (0..tc.structs.items(.field_len)[sid]) |i| {
        const before = tc.lookupStructFieldByIndex(ty, @intCast(i)) orelse return;
        const after = tc.lookupStructFieldByIndex(concrete, @intCast(i)) orelse return;
        if (before.offset != after.offset or !std.meta.eql(tc.layoutOf(before.ty), tc.layoutOf(after.ty))) return;
    }
    self.locals.items[index].ty = concrete;
}
