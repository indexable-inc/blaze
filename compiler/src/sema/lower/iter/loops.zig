const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const SymId = root.SymId;
const ItemId = root.ItemId;
const FileId = root.FileId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const NONE = root.NONE;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const receiverItem = FnLowerer.receiverItem;
const IterSpec = @import("state.zig").IterSpec;

// Iterator handles refer to SSA variables local to this function. Collect
// before inferring the callee's ABI so forwarding sees the concrete cursor.
pub fn iteratorArgument(self: *FnLowerer, value: Val, item_hint: TypeId) anyerror!Val {
    var spec = self.iterators.get(value.val) orelse
        if (self.storedIterator(value.ty) != null) try self.forIterator(value) else return value;
    spec.item_hint = item_hint;
    const vec = try self.consumeIterator(spec, .collect, typeck.TY_ERROR);
    return self.vecIntoIter(vec, self.bufferElem(vec.ty));
}

pub fn iteratorBoundItem(self: *FnLowerer, fi: FileId, bound: NodeIndex) !TypeId {
    const target_ast = &self.ws.files.items(.ast)[fi];
    if (bound == parser.null_node or target_ast.nodes.items(.tag)[bound] != .ty_path) return typeck.TY_ERROR;
    const start = target_ast.nodes.items(.lhs)[bound];
    const end = target_ast.nodes.items(.rhs)[bound];
    const target_src = self.ws.files.items(.src)[fi];
    const lex = &self.ws.files.items(.lexed)[fi];
    var i = start;
    while (i + 5 < end) : (i += 1) {
        const name = resolve.tokText(target_src, lex, i);
        if (!std.mem.eql(u8, name, "Iterator") and !std.mem.eql(u8, name, "ExactSizeIterator") and !std.mem.eql(u8, name, "IntoIterator")) continue;
        if (!std.mem.eql(u8, resolve.tokText(target_src, lex, i + 1), "<") or
            !std.mem.eql(u8, resolve.tokText(target_src, lex, i + 2), "Item") or
            !std.mem.eql(u8, resolve.tokText(target_src, lex, i + 3), "=")) continue;
        return typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, fi, i + 4, end - 1, &.{});
    }
    return typeck.TY_ERROR;
}

// The parser represents plain bindings as single-segment paths and
// modified bindings (mut/ref/@) as identifiers.
pub fn bindingSym(self: *FnLowerer, pat: NodeIndex) Allocator.Error!SymId {
    if (pat == parser.null_node) return .empty;
    const a = self.ast();
    if (a.nodes.items(.tag)[pat] != .pat_ident and
        (a.nodes.items(.tag)[pat] != .pat_path or a.nodes.items(.rhs)[pat] != a.nodes.items(.lhs)[pat] + 1)) return .empty;
    return self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[pat]));
}

pub fn loopBindingHint(self: *FnLowerer, pat: NodeIndex, body: NodeIndex) Allocator.Error!TypeId {
    const a = self.ast();
    const sym = try self.bindingSym(pat);
    if (sym == .empty) return typeck.TY_ERROR;
    const stmts = a.extra_data.items[a.nodes.items(.lhs)[body]..a.nodes.items(.rhs)[body]];
    return (try self.inferLocalUses(sym, .other, stmts, &.{})) orelse typeck.TY_ERROR;
}

pub fn isSimpleUnrollableSubtree(self: *const FnLowerer, root_node: NodeIndex) bool {
    if (root_node == parser.null_node) return true;
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhss = a.nodes.items(.lhs);
    const rhss = a.nodes.items(.rhs);
    var stack: [64]NodeIndex = undefined;
    var sp: usize = 0;
    stack[sp] = root_node;
    sp += 1;
    while (sp > 0) {
        sp -= 1;
        const n = stack[sp];
        if (n == parser.null_node) continue;
        const t = tags[n];
        switch (t) {
            .expr_break, .expr_continue, .expr_return, .expr_for, .expr_while, .expr_loop, .expr_if, .expr_match, .expr_try => return false,
            .expr_block, .expr_tuple, .expr_array, .expr_struct_lit => {
                for (a.extra_data.items[lhss[n]..rhss[n]]) |ch| {
                    if (sp >= stack.len) return false;
                    stack[sp] = ch;
                    sp += 1;
                }
            },
            .expr_call, .expr_method_call => return false,
            .stmt_let => {
                const info = a.letInfo(n);
                if (info.init_expr != parser.null_node) {
                    if (sp >= stack.len) return false;
                    stack[sp] = info.init_expr;
                    sp += 1;
                }
            },
            .stmt_expr, .stmt_expr_semi, .expr_unary, .expr_paren, .expr_cast, .expr_field => {
                if (lhss[n] != parser.null_node) {
                    if (sp >= stack.len) return false;
                    stack[sp] = lhss[n];
                    sp += 1;
                }
            },
            .expr_binary, .expr_assign, .expr_index => {
                if (sp + 2 > stack.len) return false;
                stack[sp] = lhss[n];
                stack[sp + 1] = rhss[n];
                sp += 2;
            },
            else => {},
        }
    }
    return true;
}

pub fn forIterator(self: *FnLowerer, source: Val) anyerror!IterSpec {
    if (self.iterators.get(source.val)) |spec| return spec;
    if (try customIntoIterator(self, source)) |spec| return spec;
    return (try self.iteratorSource(source, false)) orelse error.UnsupportedConstruct;
}

pub fn customIntoIterator(self: *FnLowerer, source: Val) anyerror!?IterSpec {
    const base = self.tctx.derefAll(source.ty);
    const owner = receiverItem(self.tctx, base);
    if (owner == NONE) return null;
    const trait = self.ws.interner.lookup("IntoIterator") orelse return null;
    var cursor = self.res.first_impl.get(self.res.nominalOwner(owner));
    while (cursor) |index| {
        const row = self.res.trait_impls.items[index];
        cursor = row.next_for_owner;
        if (row.trait_name != trait) continue;
        const a = &self.ws.files.items(.ast)[row.file_id];
        const info = a.implInfo(row.impl_node);
        for (info.members) |member| {
            const method = self.out.into_iter_items.get(.{ .file = row.file_id, .node = member }) orelse continue;
            const bindings = try @import("../traits/selection.zig").implReceiverSubst(self.gpa, self.ws, self.res, self.tctx, method, base);
            const target = try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, row.file_id, info.self_ty, &bindings);
            if (target != source.ty) continue;
            if (try self.forwardedIterator(source, method)) |spec| return spec;
            // Keep cursor state in the caller when into_iter forwards self.iter().
            var call = try root.resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, method, base, @splat(typeck.TY_ERROR), @splat(0), true);
            call.ret_ty = typeck.TY_ERROR;
            const result = try self.inlineIteratorCall(&call, source, &.{});
            return self.iterators.get(result.val) orelse
                (try self.iteratorSource(result, false)) orelse return error.UnsupportedConstruct;
        }
    }
    return null;
}

pub fn singleTail(a: *const parser.Ast, method: NodeIndex) ?NodeIndex {
    const body = a.fnInfo(method).body;
    if (body == parser.null_node) return null;
    const lhs = a.nodes.items(.lhs);
    const stmts = a.extra_data.items[lhs[body]..a.nodes.items(.rhs)[body]];
    if (stmts.len != 1 or a.nodes.items(.tag)[stmts[0]] != .stmt_expr) return null;
    return lhs[stmts[0]];
}

// Built-in cursors are local SSA variables. Inline a direct collection
// projection so its cursor never crosses the function ABI.
pub fn forwardedIterator(self: *FnLowerer, source: Val, method: ItemId) anyerror!?IterSpec {
    const fi = self.res.items.items(.file_id)[method];
    const a = &self.ws.files.items(.ast)[fi];
    const src_bytes = self.ws.files.items(.src)[fi];
    const lex = &self.ws.files.items(.lexed)[fi];
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    const toks = a.nodes.items(.main_tok);
    const tail = singleTail(a, self.res.items.items(.ast_node)[method]) orelse return null;
    var call = tail;
    if (tags[tail] == .expr_struct_lit) {
        const fields = a.extra_data.items[lhs[tail]..rhs[tail]];
        if (fields.len != 1 or tags[fields[0]] != .expr_struct_field) return null;
        call = rhs[fields[0]];
        if (call == parser.null_node) return null;
        const wrapper = self.ws.interner.lookup(resolve.tokText(src_bytes, lex, toks[tail])) orelse return null;
        const item = self.res.scopedType(self.res.items.items(.scope)[method], wrapper) orelse return null;
        if (self.ws.interner.lookup("next")) |next| {
            if (self.res.lookupItemMethod(item, next)) |advance| {
                const file = self.res.items.items(.file_id)[advance];
                const tree = &self.ws.files.items(.ast)[file];
                const expr = singleTail(tree, self.res.items.items(.ast_node)[advance]) orelse return null;
                if (tree.nodes.items(.tag)[expr] != .expr_method_call or tree.methodCallArgs(expr).len != 0) return null;
                const field = tree.nodes.items(.lhs)[expr];
                const bytes = self.ws.files.items(.src)[file];
                const tokens = &self.ws.files.items(.lexed)[file];
                if (tree.nodes.items(.tag)[field] != .expr_field or
                    !std.mem.eql(u8, resolve.tokText(bytes, tokens, tree.nodes.items(.main_tok)[expr]), "next") or
                    !std.mem.eql(u8, resolve.tokText(bytes, tokens, tree.nodes.items(.main_tok)[field]), resolve.tokText(src_bytes, lex, toks[fields[0]]))) return null;
                const receiver = tree.nodes.items(.lhs)[field];
                if (tree.nodes.items(.tag)[receiver] != .expr_path or
                    tree.nodes.items(.rhs)[receiver] != tree.nodes.items(.lhs)[receiver] + 1 or
                    tokens.tokens.items(.tag)[tree.nodes.items(.lhs)[receiver]] != .kw_self) return null;
            }
        }
    }
    if (tags[call] != .expr_method_call or a.methodCallArgs(call).len != 0) return null;
    const projection = lhs[call];
    if (tags[projection] != .expr_field or tags[lhs[projection]] != .expr_path or
        rhs[lhs[projection]] != lhs[lhs[projection]] + 1 or lex.tokens.items(.tag)[lhs[lhs[projection]]] != .kw_self) return null;
    const name = resolve.tokText(src_bytes, lex, toks[call]);
    const mutable = std.mem.eql(u8, name, "iter_mut");
    const borrow = mutable or std.mem.eql(u8, name, "iter");
    if (!borrow and !std.mem.eql(u8, name, "into_iter")) return null;
    const key = self.ws.interner.lookup(resolve.tokText(src_bytes, lex, toks[projection])) orelse return null;
    const field = self.tctx.lookupStructField(self.tctx.derefAll(source.ty), key) orelse return null;
    switch (self.tctx.types.items(.tag)[field.ty]) {
        .array, .vec_ty, .map_ty, .set_ty => {},
        else => return null,
    }
    const collection = try self.emitLoadTyped(source.val, field.offset, field.ty);
    var spec = (try self.iteratorSource(collection, borrow)) orelse return error.UnsupportedConstruct;
    spec.mutable = mutable;
    return spec;
}

pub fn lowerForExpr(self: *FnLowerer, loop_tok: u32, span_s: u32, span_e: u32) anyerror!Val {
    const a = self.ast();
    const elems = a.extra_data.items[span_s..span_e];
    const pat_node = elems[0];
    const iter_node = elems[1];
    const body_node = elems[2];

    // 2. For `for x in [[...], ...]` (arrays of untyped byte arrays) or `for op in [0x01, ...]`,
    //    if the array literal elements are untyped integer literals used as `&[u8]` in `body`, hint `u8`!
    if (a.nodes.items(.tag)[iter_node] != .expr_range or a.nodes.items(.rhs)[iter_node] == parser.null_node) {
        var iter_hint: TypeId = typeck.TY_ERROR;
        if (a.nodes.items(.tag)[iter_node] == .expr_array) {
            const el_s = a.nodes.items(.lhs)[iter_node];
            const el_e = a.nodes.items(.rhs)[iter_node];
            const elem_hint = if (a.nodes.items(.tag)[pat_node] == .pat_tuple) blk: {
                const pats = a.extra_data.items[a.nodes.items(.lhs)[pat_node]..a.nodes.items(.rhs)[pat_node]];
                const fields = try self.gpa.alloc(TypeId, pats.len);
                defer self.gpa.free(fields);
                var known = false;
                for (pats, fields) |pat, *field| {
                    if (a.nodes.items(.tag)[pat] == .pat_rest) break :blk typeck.TY_ERROR;
                    field.* = try self.loopBindingHint(pat, body_node);
                    known = known or field.* != typeck.TY_ERROR;
                }
                break :blk if (known) try self.tctx.internTuple(self.gpa, fields) else typeck.TY_ERROR;
            } else try self.loopBindingHint(pat_node, body_node);
            if (elem_hint != typeck.TY_ERROR) {
                iter_hint = try self.tctx.internArray(self.gpa, elem_hint, el_e - el_s);
            } else if (el_e > el_s and a.nodes.items(.tag)[a.extra_data.items[el_s]] == .expr_array) {
                // Array of untyped literal arrays (e.g. `[[0x49, 0x89, 0xc7], ...]`) -> default inner elem to `u8` if all literals fit in `u8`!
                var all_u8 = true;
                for (a.extra_data.items[el_s..el_e]) |sub_arr| {
                    if (a.nodes.items(.tag)[sub_arr] != .expr_array) {
                        all_u8 = false;
                        break;
                    }
                    const ss = a.nodes.items(.lhs)[sub_arr];
                    const se = a.nodes.items(.rhs)[sub_arr];
                    for (a.extra_data.items[ss..se]) |lit_n| {
                        if (a.nodes.items(.tag)[lit_n] != .expr_literal) {
                            all_u8 = false;
                            break;
                        }
                        const iv = typeck.parseRustInt(self.tokSlice(a.nodes.items(.main_tok)[lit_n])) orelse 256;
                        if (iv > 255) {
                            all_u8 = false;
                            break;
                        }
                    }
                    if (!all_u8) break;
                }
                if (all_u8) {
                    const first_sub = a.extra_data.items[el_s];
                    const sub_len: u32 = a.nodes.items(.rhs)[first_sub] - a.nodes.items(.lhs)[first_sub];
                    const inner_arr = try self.tctx.internArray(self.gpa, typeck.TY_U8, sub_len);
                    iter_hint = try self.tctx.internArray(self.gpa, inner_arr, el_e - el_s);
                }
            }
        }
        const first_cursor = self.next_var_id;
        const source = try self.lowerExprWithHint(iter_node, iter_hint);
        if (self.recovering and source.ty == typeck.TY_ERROR) return try self.poisonVal();
        try self.consumeLocal(iter_node, .move);
        const iter = self.forIterator(source) catch |err| {
            if (err == error.UnsupportedConstruct) {
                const tok = a.nodes.items(.main_tok)[iter_node];
                const name = if (tok < self.lexed().tokens.len) self.tokSlice(tok) else "IntoIterator";
                self.noteError("UnsupportedIterator", name, iter_node, "cannot iterate over this value");
            }
            return err;
        };
        return self.consumeIterator(iter, .{ .body = .{ .pat = pat_node, .block = body_node, .first_cursor = first_cursor } }, typeck.TY_VOID);
    }
    const r_tok = a.nodes.items(.main_tok)[iter_node];
    const inclusive = self.lexed().tokens.items(.tag)[r_tok] == .dot_dot_eq;
    const r_lhs = a.nodes.items(.lhs)[iter_node];
    const r_rhs = a.nodes.items(.rhs)[iter_node];

    // Unroll tiny constant ranges (`for i in 0..5 { ... }`) with simple straight-line bodies
    // (no break/continue/return/nested loops), eliminating loop control and exposing constant offsets to SROA.
    if (self.opts.collect_errors <= 1 and !inclusive and r_lhs != parser.null_node and r_rhs != parser.null_node and
        a.nodes.items(.tag)[r_lhs] == .expr_literal and a.nodes.items(.tag)[r_rhs] == .expr_literal and
        a.nodes.items(.tag)[body_node] == .expr_block)
    {
        if (typeck.parseRustInt(self.tokSlice(a.nodes.items(.main_tok)[r_lhs]))) |lo_u| {
            if (typeck.parseRustInt(self.tokSlice(a.nodes.items(.main_tok)[r_rhs]))) |hi_u| {
                const b_s = a.nodes.items(.lhs)[body_node];
                const b_e = a.nodes.items(.rhs)[body_node];
                if (hi_u > lo_u and hi_u - lo_u <= 5 and b_e - b_s <= 6 and
                    self.isSimpleUnrollableSubtree(body_node))
                {
                    const start_hint = try self.lowerExpr(r_lhs);
                    const idx_ty = if (start_hint.ty != typeck.TY_ERROR) start_hint.ty else typeck.TY_USIZE;
                    var k: u64 = lo_u;
                    while (k < hi_u) : (k += 1) {
                        const saved = self.locals.items.len;
                        try self.bindPattern(pat_node, .{ .kind = .scalar, .ty = idx_ty, .val = try self.b.constU64(k) }, idx_ty);
                        _ = try self.lowerExpr(body_node);
                        self.locals.shrinkRetainingCapacity(saved);
                    }
                    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                }
            }
        }
    }

    const start_val = try self.lowerExpr(r_lhs);
    if (self.recovering and start_val.ty == typeck.TY_ERROR) return try self.poisonVal();
    const end_val = try self.lowerExprWithHint(r_rhs, start_val.ty);
    if (self.recovering and end_val.ty == typeck.TY_ERROR) return try self.poisonVal();
    const idx_ty = if (start_val.ty != typeck.TY_ERROR) start_val.ty else typeck.TY_USIZE;
    const signed = self.tctx.isSigned(idx_ty);

    const idx_var = self.allocVarId();
    const start_v = try self.toScalar(start_val);
    try self.b.writeVar(idx_var, self.b.current_block, start_v);
    const end_v = try self.toScalar(end_val);

    const hdr_blk = try self.b.createBlock();
    const body_blk = try self.b.createBlock();
    const step_blk = try self.b.createBlock();
    const exit_blk = try self.b.createBlock();

    if (inclusive) {
        const init_ok = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, start_v, end_v);
        try self.b.branch(init_ok, hdr_blk, exit_blk);

        self.b.switchToBlock(hdr_blk);
        try self.b.jump(body_blk);
    } else {
        try self.b.jump(hdr_blk);
        self.b.switchToBlock(hdr_blk);
        const cur_i = try self.b.readVar(idx_var, hdr_blk);
        const cond = try self.b.cmp(if (signed) .cmp_lt else .cmp_ult, cur_i, end_v);
        try self.b.branch(cond, body_blk, exit_blk);
    }

    self.b.switchToBlock(body_blk);
    try self.b.sealBlock(body_blk);
    const saved_locals = self.locals.items.len;
    const var_name = try typeck.extractPatNameInAst(self.ast(), self.gpa, self.ws, self.file_id, pat_node);
    if (var_name != .empty) {
        try self.locals.append(self.gpa, .{
            .name = var_name,
            .kind = .scalar_var,
            .ty = idx_ty,
            .slot_a = idx_var,
        });
    }
    try self.loops.append(self.gpa, .{
        .label = self.loopLabel(loop_tok),
        .continue_blk = step_blk,
        .break_blk = exit_blk,
        .break_var = null,
        .break_ty = typeck.TY_VOID,
        .has_break_val = false,
    });
    _ = try self.lowerBlock(body_node);
    _ = self.loops.pop();
    self.locals.shrinkRetainingCapacity(saved_locals);
    if (!self.isTerminated()) {
        try self.b.jump(step_blk);
    }

    self.b.switchToBlock(step_blk);
    try self.b.sealBlock(step_blk);
    const i_before = try self.b.readVar(idx_var, step_blk);
    if (inclusive) {
        const at_end = try self.b.cmp(.cmp_eq, i_before, end_v);
        const inc_blk = try self.b.createBlock();
        try self.b.branch(at_end, exit_blk, inc_blk);

        self.b.switchToBlock(inc_blk);
        try self.b.sealBlock(inc_blk);
        const one = try self.b.constU64(1);
        const next_i = try self.b.add(i_before, one);
        try self.b.writeVar(idx_var, inc_blk, next_i);
        try self.b.jump(hdr_blk);
    } else {
        const one = try self.b.constU64(1);
        const next_i = try self.b.add(i_before, one);
        try self.b.writeVar(idx_var, step_blk, next_i);
        try self.b.jump(hdr_blk);
    }

    try self.b.sealBlock(hdr_blk);
    self.b.switchToBlock(exit_blk);
    try self.b.sealBlock(exit_blk);
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}
