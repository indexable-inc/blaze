const root = @import("../../lower.zig");
const std = root.std;
const lexer = root.lexer;
const parser = root.parser;
const typeck = root.typeck;
const macro = root.macro;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const BlockId = root.BlockId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;

/// Closures may be lowered after this invocation has returned.
pub fn retainMacroAst(self: *FnLowerer, ast: *parser.Ast) !*parser.Ast {
    try self.out.macro_asts.ensureUnusedCapacity(self.gpa, 1);
    const tree = try self.gpa.create(parser.Ast);
    tree.* = ast.*;
    ast.* = .{};
    self.out.macro_asts.appendAssumeCapacity(tree);
    return tree;
}

fn matchResult(self: *FnLowerer, cond: root.ValueId, assertion: bool) !Val {
    if (!assertion) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = cond };
    try self.emitBoundsCheck(cond);
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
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
        const value = if (self.opts.guest_env) |env| env.get(key) else blk: {
            const terminated = try self.gpa.dupeSentinel(u8, key, 0);
            defer self.gpa.free(terminated);
            break :blk root.workspace.envVar(terminated.ptr);
        };
        return self.literalBytes(value orelse {
            self.noteError("UnsetVariable", self.tokSlice(first), macro_node, "environment variable is not set at compile time");
            if (!self.opts.json_errors and self.opts.collect_errors <= 1) std.debug.print("  -> env!({s}): not set at compile time, in {s}\n", .{ self.tokSlice(first), self.ws.interner.get(self.ws.files.items(.path)[self.file_id]) });
            return error.UnsupportedConstruct;
        }, try self.tctx.internRef(self.gpa, typeck.TY_STR, false));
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
    if (eql(u8, name, "assert_unsafe_precondition")) {
        var check = try parser.parsePrecondition(self.gpa, self.src(), &self.lexed().tokens, first, limit, &self.ast().cfg_env);
        defer check.deinit(self.gpa);
        if (check.ast.summary.error_count != 0 or check.condition == parser.null_node) return error.UnsupportedConstruct;
        if (!eql(u8, self.tokSlice(first), "check_library_ub") and !eql(u8, self.tokSlice(first), "check_language_ub")) return error.UnsupportedConstruct;
        // The compiler's optional UB checks follow debug_assertions.
        if (!self.ast().cfg_env.debug_assertions) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        const saved = self.macro_ast;
        self.macro_ast = try retainMacroAst(self, &check.ast);
        defer self.macro_ast = saved;

        const inputs = try self.gpa.alloc(struct { ty: TypeId, value: Val }, check.bindings.items.len);
        defer self.gpa.free(inputs);
        for (check.bindings.items, inputs) |binding, *input| {
            input.ty = try root.resolveLowerTypeInAst(self.ast(), self.gpa, self.ws, self.res, self.tctx, self.file_id, binding.ty, &self.localSubst());
            input.value = try self.lowerExprWithHint(binding.arg, input.ty);
        }
        const saved_loc = self.locals.items.len;
        defer self.locals.shrinkRetainingCapacity(saved_loc);
        for (check.bindings.items, inputs) |binding, input| {
            try self.bindVal(try self.ws.interner.intern(self.gpa, self.tokSlice(binding.name_tok)), input.value, input.ty);
        }
        const condition = try self.toScalar(try self.lowerExprWithHint(check.condition, typeck.TY_BOOL));
        try self.emitBoundsCheck(condition);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    const assert_matches = eql(u8, name, "assert_matches") or eql(u8, name, "debug_assert_matches");
    if (assert_matches or eql(u8, name, "matches")) {
        var mp = try parser.parseMatchesFromTokens(self.gpa, self.src(), &self.lexed().tokens, first, limit, &self.ast().cfg_env, assert_matches);
        defer mp.deinit(self.gpa);
        if (mp.ast.summary.error_count != 0) return error.UnsupportedConstruct;
        if (eql(u8, name, "debug_assert_matches") and !self.ast().cfg_env.debug_assertions)
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        const tree = try retainMacroAst(self, &mp.ast);
        const saved = self.macro_ast;
        self.macro_ast = tree;
        defer self.macro_ast = saved;

        const scrut = try self.lowerExpr(mp.expr);
        const pcond = try self.emitPatCondition(mp.pat, scrut);
        if (mp.guard == parser.null_node) {
            return matchResult(self, pcond orelse try self.b.constU64(1), assert_matches);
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
        defer self.locals.shrinkRetainingCapacity(saved_loc);
        try self.bindPattern(mp.pat, scrut, scrut.ty);
        const gv = try self.toScalar(try self.lowerExprWithHint(mp.guard, typeck.TY_BOOL));
        try self.b.writeVar(res_v, self.b.current_block, gv);
        try self.b.jump(d_blk);
        self.b.switchToBlock(d_blk);
        try self.b.sealBlock(d_blk);
        return matchResult(self, try self.b.readVar(res_v, d_blk), assert_matches);
    }
    if (eql(u8, name, "addr_of") or eql(u8, name, "addr_of_mut")) {
        const is_mut = eql(u8, name, "addr_of_mut");
        var parsed = try parser.parseExprsFromTokens(self.gpa, self.src(), &self.lexed().tokens, first, limit, &self.ast().cfg_env);
        defer parsed.deinit(self.gpa);
        if (parsed.ast.summary.error_count != 0 or parsed.args.items.len != 1) return error.UnsupportedConstruct;
        const tree = try retainMacroAst(self, &parsed.ast);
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
    const unimplemented = eql(u8, name, "unimplemented");
    const stderr = unimplemented or eql(u8, name, "eprint") or eql(u8, name, "eprintln") or eql(u8, name, "eprintln_locked");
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
    const tree = try retainMacroAst(self, &parsed.ast);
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
        if (unimplemented and args.len == 0) try self.formatLiteral(buf, "not implemented");
        if (!eql(u8, name, "print") and !eql(u8, name, "eprint")) try self.formatLiteral(buf, "\n");
        const data = try self.coerceToByteSlice(buf);
        const result = try self.emitEntryAlloca(16, 8);
        _ = try self.b.call(try self.helper(.fd_write_all), .void, &.{ result, try self.b.constU64(if (stderr) 2 else 1), data.val, data.len });
        if (unimplemented) {
            try self.emitTrap(101);
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        }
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
            try self.consumeLocal(args[0], .move);
            for (args[1..]) |arg| {
                try self.pushVec(vec, try self.lowerExprWithHint(arg, elem));
                try self.consumeLocal(arg, .move);
            }
        }
        return vec;
    }
    if (args.len == 0 or (!plain and args.len < 2)) return error.UnsupportedConstruct;
    const left = try self.lowerExpr(args[0]);
    const right = if (plain) left else try self.lowerExprWithHint(args[1], left.ty);
    if (self.recovering and (left.ty == typeck.TY_ERROR or right.ty == typeck.TY_ERROR)) return self.poisonVal();
    const cond = if (plain) try self.toScalar(left) else try @import("binary.zig").equalityValue(self, left, right);
    try self.emitBoundsCheck(try self.b.cmp(if (ne) .cmp_eq else .cmp_ne, cond, try self.b.constU64(0)));
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}
