const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const SymId = root.SymId;
const FileId = root.FileId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const NONE = root.NONE;
const substWithUses = root.substWithUses;
const ClosureRecord = root.ClosureRecord;
const max_params = root.max_params;
const Val = root.Val;
const ensureClosureFn = root.ensureClosureFn;
const movesByValue = @import("../traits/ownership.zig").movesByValue;
const FnLowerer = root.FnLowerer;
const patternLeafInAst = FnLowerer.patternLeafInAst;
const ConditionClauses = FnLowerer.ConditionClauses;
const resolveLowerTypeInAst = root.resolveLowerTypeInAst;
const lowerArgument = @import("construct.zig").lowerArgument;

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
        if (movesByValue(self.tctx, expected)) try self.consumeLocal(node, .move);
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

pub fn finishClosureInference(self: *FnLowerer, tail: TypeId, returns: TypeId, try_error: TypeId) Allocator.Error!TypeId {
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
