const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const parser = root.parser;
const typeck = root.typeck;
const SymId = root.SymId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const FnLowerer = root.FnLowerer;
const InferredBinding = FnLowerer.InferredBinding;
const pushNodeChildren = root.pushNodeChildren;
const inferIntLitType = root.inferIntLitType;
const resolveLowerTypeInAst = root.resolveLowerTypeInAst;
const LocalHintKind = @import("hints.zig").LocalHintKind;

pub fn inferLocalUses(self: *FnLowerer, var_sym: SymId, kind: LocalHintKind, stmts: []const NodeIndex, closure_params: []const InferredBinding) Allocator.Error!?TypeId {
    return inferUses(self, var_sym, kind, stmts, closure_params, null);
}

pub fn inferUses(self: *FnLowerer, var_sym: SymId, kind: LocalHintKind, stmts: []const NodeIndex, closure_params: []const InferredBinding, projections: ?[]TypeId) Allocator.Error!?TypeId {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhss = a.nodes.items(.lhs);
    const rhss = a.nodes.items(.rhs);
    const target_name = self.ws.interner.get(var_sym);
    var elem_ty: ?TypeId = null;
    var view_fallback: ?TypeId = null;

    var stack: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer stack.deinit(self.gpa);
    for (stmts, 0..) |stmt, i| {
        if (tags[stmt] == .stmt_let) {
            const info = a.letInfo(stmt);
            const pat = info.pat;
            const binding = try typeck.extractPatNameInAst(self.ast(), self.gpa, self.ws, self.file_id, pat);
            // A slice view shares its backing allocation's element type. Trace
            // the view's uses before choosing a stride for the initializer.
            const init = info.init_expr;
            if (kind == .vector and binding != .empty and init != parser.null_node and
                tags[init] == .expr_method_call and a.methodCallArgs(init).len == 0 and
                try self.localPathSym(lhss[init]) == var_sym)
            {
                const op = @import("../call/registry.zig").operation(self.tokSlice(a.nodes.items(.main_tok)[init]));
                if (op == .as_slice or op == .as_mut_slice) {
                    const view = if (info.ty != parser.null_node)
                        try resolveLowerTypeInAst(a, self.gpa, self.ws, self.res, self.tctx, self.file_id, info.ty, &self.localSubst())
                    else
                        try self.inferLocalUses(binding, .other, stmts[i + 1 ..], closure_params) orelse typeck.TY_ERROR;
                    if (self.tctx.sliceElemType(view)) |elem| {
                        if (elem != typeck.TY_ERROR and !FnLowerer.typeHasParam(self.tctx, elem))
                            return try self.tctx.internVec(self.gpa, elem);
                    }
                }
            }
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
        // Equality constrains the pointee on either side. Only propagate
        // concrete pointer types, never a nominal PartialEq implementation.
        if (kind == .other and tags[n] == .expr_binary) {
            const op = self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[n]];
            if (op == .eq_eq or op == .bang_eq) {
                const sides = [2]NodeIndex{ lhss[n], rhss[n] };
                for (sides, 0..) |side, i| {
                    if (try self.localPathSym(side) != var_sym) continue;
                    const peer = try self.localPathSym(sides[1 - i]);
                    if (peer == .empty or peer == var_sym) continue;
                    const binding = self.lookupLocal(peer) orelse continue;
                    if (@import("../traits/mono.zig").isRawPointer(self.tctx, binding.ty) and
                        !FnLowerer.typeHasUnknown(self.tctx, binding.ty)) return binding.ty;
                }
            }
        }
        if (kind == .result_vec and tags[n] != .expr_macro_call) {
            if (tags[n] == .expr_binary) {
                const op = self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[n]];
                if (op == .eq_eq or op == .bang_eq)
                    if (try resultViewHint(self, var_sym, &.{ lhss[n], rhss[n] })) |hint| return hint;
            }
            if (tags[n] != .expr_closure) try pushNodeChildren(self.gpa, a, n, lhss[n], rhss[n], &stack);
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
                // Writes through tuple bindings constrain a vector before the first push.
                if (kind == .vector and tags[parts[0]] == .pat_tuple and tags[parts[1]] == .expr_unary and
                    self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[parts[1]]] == .amp and
                    try self.localPathSym(lhss[parts[1]]) == var_sym)
                {
                    const pats = a.extra_data.items[lhss[parts[0]]..rhss[parts[0]]];
                    const fields = try self.gpa.alloc(TypeId, pats.len);
                    defer self.gpa.free(fields);
                    var constrained = false;
                    for (pats, fields) |pat, *field| {
                        field.* = try self.loopBindingHint(pat, parts[2]);
                        if (field.* != typeck.TY_ERROR and self.tctx.types.items(.tag)[field.*] == .option_ty) constrained = true else field.* = typeck.TY_ERROR;
                    }
                    if (constrained) return try self.tctx.internVec(self.gpa, try self.tctx.internTuple(self.gpa, fields));
                }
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
                if (kind == .other and tags[lhss[n]] == .expr_unary and
                    self.lexed().tokens.items(.tag)[a.nodes.items(.main_tok)[lhss[n]]] == .star and
                    try self.localPathSym(lhss[lhss[n]]) == var_sym)
                {
                    if (try self.hintReceiverType(rhss[n], stmts, n)) |ty| return ty;
                }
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
                                if (kind == .other and segs.len >= 2) {
                                    if (root.primitiveFromName(self.tokSlice(segs.toks[segs.len - 2]))) |num| {
                                        if (self.tctx.isInt(num) or self.tctx.isFloat(num)) return try self.tctx.internArray(self.gpa, typeck.TY_U8, self.tctx.layoutOf(num).size);
                                    }
                                }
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
                            if (kind == .vector and !borrowed) {
                                if (try @import("../call/infer_generic.zig").vectorArgumentHint(self, item, cargs, ai, ty)) |hint| return hint;
                            }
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
                } else if (receiver == var_sym and args.len == 1 and (std.mem.eql(u8, mname, "copy_from_slice") or (kind == .vector and std.mem.eql(u8, mname, "extend_from_slice")))) {
                    var source_node = args[0];
                    if (tags[source_node] == .expr_unary) source_node = lhss[source_node];
                    if (tags[source_node] == .expr_index) source_node = lhss[source_node];
                    if (kind == .array and tags[source_node] == .expr_method_call and a.methodCallArgs(source_node).len == 0) {
                        const method = self.tokSlice(a.nodes.items(.main_tok)[source_node]);
                        if (std.mem.eql(u8, method, "to_le_bytes") or std.mem.eql(u8, method, "to_be_bytes") or std.mem.eql(u8, method, "to_ne_bytes")) {
                            if (try self.hintReceiverType(lhss[source_node], stmts, n)) |ty| {
                                if (self.tctx.isInt(self.tctx.derefAll(ty))) return typeck.TY_SLICE_U8;
                            }
                        }
                    }
                    const source = try self.localPathSym(source_node);
                    var params = closure_params;
                    const source_ty = while (params.len != 0) {
                        const param = params[params.len - 1];
                        if (param.name == source) break param.ty;
                        params = params[0 .. params.len - 1];
                    } else if (self.lookupLocal(source)) |local| local.ty else typeck.TY_ERROR;
                    const elem = self.arrayElemHint(source_ty);
                    if (kind == .vector) {
                        // An unknown slice must constrain the stride at lowering
                        // time, before a later unsuffixed push defaults to i32.
                        if (elem == typeck.TY_ERROR) return null;
                        return try self.tctx.internVec(self.gpa, elem);
                    }
                    if (elem != typeck.TY_ERROR) {
                        elem_ty = elem;
                        if (kind == .other) {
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
                        if (kind == .vector and borrowed and resolved_item == null and ai == 1 and args.len == 1 and
                            (std.mem.eql(u8, mname, "read") or std.mem.eql(u8, mname, "read_exact")))
                            return try self.tctx.internVec(self.gpa, typeck.TY_U8);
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
                if (kind == .result_vec) {
                    if (parsed.args.items.len >= 2 and bang > 0 and (std.mem.eql(u8, self.tokSlice(bang - 1), "assert_eq") or
                        std.mem.eql(u8, self.tokSlice(bang - 1), "assert_ne")))
                        if (try resultViewHint(self, var_sym, parsed.args.items[0..2])) |hint| return hint;
                    continue;
                }
                if (try self.inferLocalUses(var_sym, kind, parsed.args.items, closure_params)) |ty| return ty;
                // A fixed-size return can constrain the other operand even
                // when the method receiver is declared inside the loop.
                if (parsed.args.items.len >= 2 and bang > 0 and (std.mem.eql(u8, self.tokSlice(bang - 1), "assert_eq") or std.mem.eql(u8, self.tokSlice(bang - 1), "assert_ne"))) {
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
                        if (kind == .array and !wrapped and mtags[call] == .expr_path) {
                            const peer = self.lookupLocal(try self.localPathSym(call)) orelse continue;
                            if (peer.ty < self.tctx.types.len and self.tctx.types.items(.tag)[peer.ty] == .array and
                                self.arrayElemHint(peer.ty) != typeck.TY_ERROR) return peer.ty;
                        }
                        if (mtags[call] != .expr_call) continue;
                        const callee = parsed.ast.nodes.items(.lhs)[call];
                        if (mtags[callee] != .expr_path) continue;
                        const path = self.collectPathSegments(parsed.ast.nodes.items(.lhs)[callee], parsed.ast.nodes.items(.rhs)[callee]);
                        if (kind == .other and !wrapped and path.len == 1 and std.mem.eql(u8, self.tokSlice(path.toks[0]), "Ok")) {
                            const args = parsed.ast.callArgs(call);
                            if (args.len == 1) {
                                if (try self.hintReceiverType(args[0], &.{}, call)) |payload|
                                    return try self.tctx.internResult(self.gpa, payload, typeck.TY_ERROR);
                            }
                        }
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

// Comparing a borrowed Result view constrains the owned Vec stride
// before capture. The view's borrowed error does not fix the owned error.
fn resultViewHint(self: *FnLowerer, var_sym: SymId, operands: []const NodeIndex) Allocator.Error!?TypeId {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhss = a.nodes.items(.lhs);
    for (operands, 0..) |view, i| {
        const other = operands[1 - i];
        if (tags[view] != .expr_method_call or try self.localPathSym(lhss[view]) != var_sym or
            !std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[view]), "as_deref") or
            tags[other] != .expr_call or a.callArgs(other).len != 1) continue;
        const ctor = try self.localPathSym(lhss[other]);
        if (ctor == .empty or !std.mem.eql(u8, self.ws.interner.get(ctor), "Ok")) continue;
        const expected = try self.localPathSym(a.callArgs(other)[0]);
        const binding = self.lookupLocal(expected) orelse continue;
        const target = self.tctx.derefAll(binding.ty);
        const elem = if (target == typeck.TY_SLICE_U8) typeck.TY_U8 else if (self.tctx.types.items(.tag)[target] == .slice) self.tctx.types.items(.a)[target] else continue;
        return try self.tctx.internResult(self.gpa, try self.tctx.internVec(self.gpa, elem), typeck.TY_ERROR);
    }
    return null;
}
