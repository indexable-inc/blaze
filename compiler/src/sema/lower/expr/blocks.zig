const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const SymId = root.SymId;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const Val = root.Val;
const isPairType = root.isPairType;
const pairKind = root.pairKind;
const FnLowerer = root.FnLowerer;
const resolveLowerTypeInAst = root.resolveLowerTypeInAst;

// Iterator lowering pushes the loop context just before entering its body.
const PendingForLabel = struct {
    body_node: NodeIndex = parser.null_node,
    label: []const u8 = "",
    loop_depth: usize = 0,
};
pub threadlocal var pending_for_label: PendingForLabel = .{};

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
        const start = a.nodes.items(.lhs)[item];
        const end = a.nodes.items(.rhs)[item];
        const tags = self.lexed().tokens.items(.tag);
        // The module use resolver cannot see a block-local enum. Consult
        // the resolver's complete block index even for forward declarations.
        if (start + 2 < end and tags[start + 1] == .colon_colon and tags[start + 2] == .star) {
            if (self.ws.interner.lookup(self.tokSlice(start))) |name| {
                const declared = if (self.macro_ast == null) self.res.blockType(self.file_id, block, name) else null;
                if (declared orelse self.lookupBlockUse(name)) |owner| {
                    if (self.res.items.items(.kind)[owner] == .enum_def) {
                        try globs.append(self.gpa, owner);
                        continue;
                    }
                }
            }
        }
        try resolve.collectBlockUse(self.gpa, self.ws, self.res, self.file_id, self.scope, start, end, &self.use_aliases, &globs);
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
            const let_locks = self.held_locks.items.len;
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
                for (self.held_locks.items[let_locks..]) |*held| {
                    if (held.binding != null or held.guard_ty == typeck.TY_VOID) continue;
                    for (self.locals.items[first_local..], first_local..) |loc, loc_idx| {
                        if (carriesLockGuard(self.tctx, loc.ty, held.guard_ty)) {
                            held.binding = loc_idx;
                            break;
                        }
                    }
                }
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

fn carriesLockGuard(tctx: *const typeck.TypeContext, ty: TypeId, guard_ty: TypeId) bool {
    if (guard_ty == typeck.TY_VOID or ty == typeck.TY_ERROR or ty >= tctx.types.len) return false;
    if (ty == guard_ty) return true;
    const tag = tctx.types.items(.tag)[ty];
    if (tag == .ref_imm and tctx.types.items(.tag)[guard_ty] == .ref_mut and
        tctx.types.items(.a)[ty] == tctx.types.items(.a)[guard_ty]) return true;
    if (tag == .result_ty or tag == .option_ty)
        return carriesLockGuard(tctx, tctx.types.items(.a)[ty], guard_ty);
    return false;
}
