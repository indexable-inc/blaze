const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const ensureClosureFn = root.ensureClosureFn;
const ensureBytesEqFn = root.ensureBytesEqFn;
const FnLowerer = root.FnLowerer;

pub fn sequenceContains(self: *FnLowerer, seq: Val, elem: TypeId, target: Val) anyerror!Val {
    const check = try self.b.createBlock();
    const body = try self.b.createBlock();
    const done = try self.b.createBlock();
    const index = self.allocVarId();
    const found = self.allocVarId();
    const zero = try self.b.constU64(0);
    try self.b.writeVar(index, self.b.current_block, zero);
    try self.b.writeVar(found, self.b.current_block, zero);
    try self.b.jump(check);
    self.b.switchToBlock(check);
    const i = try self.b.readVar(index, check);
    try self.b.branch(try self.b.cmp(.cmp_ult, i, seq.len), body, done);
    self.b.switchToBlock(body);
    try self.b.sealBlock(body);
    const ptr = try self.b.gep(seq.val, i, @max(1, self.tctx.layoutOf(elem).size));
    const same = try self.emitGenericEq(try self.emitLoadTyped(ptr, 0, elem), target);
    try self.b.writeVar(found, self.b.current_block, same);
    try self.b.writeVar(index, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
    try self.b.branch(same, done, check);
    try self.b.sealBlock(check);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.readVar(found, done) };
}

pub const TrimPattern = union(enum) { substring: Val, chars: Val, predicate: Val, until_match: Val };

pub fn trimPattern(self: *FnLowerer, view: *Val, pattern: TrimPattern, suffix: bool) anyerror!void {
    const header = try self.b.createBlock();
    const compare = try self.b.createBlock();
    const advance = try self.b.createBlock();
    const done = try self.b.createBlock();
    const removed = self.allocVarId();
    const zero = try self.b.constU64(0);
    const minimum = if (pattern == .substring) pattern.substring.len else try self.b.constU64(1);
    const nonempty = try self.b.cmp(.cmp_ne, minimum, zero);
    try self.b.writeVar(removed, self.b.current_block, zero);
    try self.b.jump(header);
    self.b.switchToBlock(header);
    const offset = try self.b.readVar(removed, header);
    const remaining = try self.b.sub(view.len, offset);
    try self.b.branch(try self.b.bitAnd(nonempty, try self.b.cmp(.cmp_ule, minimum, remaining)), compare, done);
    self.b.switchToBlock(compare);
    try self.b.sealBlock(compare);
    var start = if (suffix) try self.b.sub(remaining, minimum) else offset;
    var width = minimum;
    const same = if (pattern == .substring) blk: {
        const ptr = try self.b.add(view.val, start);
        break :blk try self.sequenceEq(.{ .kind = .slice, .ty = view.ty, .val = ptr, .len = minimum }, pattern.substring);
    } else blk: {
        // A valid str ends on a scalar boundary with at most three continuation bytes.
        if (suffix) {
            for (0..3) |_| {
                const byte = try self.b.load8(try self.b.gep(view.val, start, 1), 0);
                const continuation = try self.b.cmp(.cmp_eq, try self.b.bitAnd(byte, try self.b.constU64(0xc0)), try self.b.constU64(0x80));
                start = try self.b.sub(start, continuation);
            }
        }
        const scalar = try self.readScalarAt(try self.b.gep(view.val, start, 1));
        width = scalar.width;
        if (pattern == .chars)
            break :blk (try self.sequenceContains(pattern.chars, typeck.TY_CHAR, scalar.ch)).val;
        const env = if (pattern == .until_match) pattern.until_match else pattern.predicate;
        const cid = self.tctx.types.items(.a)[self.tctx.derefAll(env.ty)];
        const record = &self.out.closures.items[cid];
        if (record.parse_target != null) return error.UnsupportedConstruct;
        const tree = record.macro_ast orelse &self.ws.files.items(.ast)[record.file_id];
        if (tree.closureInfo(record.node).param_count != 1) return error.UnsupportedConstruct;
        const callee = try ensureClosureFn(self.gpa, self.ws, self.res, self.tctx, self.out, cid, &.{typeck.TY_CHAR}, typeck.TY_BOOL, .environment);
        const hit = try self.toScalar(try self.emitPreEvaluatedCall(callee, env, &.{scalar.ch}));
        break :blk if (pattern == .until_match) try self.b.cmp(.cmp_eq, hit, zero) else hit;
    };
    try self.b.branch(same, advance, done);
    self.b.switchToBlock(advance);
    try self.b.sealBlock(advance);
    try self.b.writeVar(removed, advance, try self.b.add(offset, width));
    try self.b.jump(header);
    try self.b.sealBlock(header);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    if (!suffix) view.val = try self.b.add(view.val, offset);
    view.len = remaining;
}

pub fn sequenceEq(self: *FnLowerer, left: Val, right: Val) anyerror!ValueId {
    // A write through a generic wrapper can leave the caller's vec![]
    // element unresolved. Use the opposite operand's layout for that hole.
    const lhs = self.tctx.sliceElemType(left.ty) orelse typeck.TY_U8;
    const rhs = self.tctx.sliceElemType(right.ty) orelse typeck.TY_U8;
    const elem = if (lhs == typeck.TY_ERROR) rhs else lhs;
    const other = if (rhs == typeck.TY_ERROR) lhs else rhs;
    if (elem == typeck.TY_U8 and other == typeck.TY_U8) {
        const eq_fn = try ensureBytesEqFn(self.gpa, self.out);
        return self.b.call(eq_fn, .u64, &.{ left.val, left.len, right.val, right.len });
    }
    const check = try self.b.createBlock();
    const body = try self.b.createBlock();
    const done = try self.b.createBlock();
    const index = self.allocVarId();
    const equal = self.allocVarId();
    const same_len = try self.b.cmp(.cmp_eq, left.len, right.len);
    try self.b.writeVar(equal, self.b.current_block, same_len);
    try self.b.writeVar(index, self.b.current_block, try self.b.constU64(0));
    try self.b.branch(same_len, check, done);
    self.b.switchToBlock(check);
    const i = try self.b.readVar(index, check);
    try self.b.branch(try self.b.cmp(.cmp_ult, i, left.len), body, done);
    self.b.switchToBlock(body);
    try self.b.sealBlock(body);
    const lp = try self.b.gep(left.val, i, @max(1, self.tctx.layoutOf(elem).size));
    const rp = try self.b.gep(right.val, i, @max(1, self.tctx.layoutOf(other).size));
    const same = try self.emitGenericEq(try self.emitLoadTyped(lp, 0, elem), try self.emitLoadTyped(rp, 0, other));
    try self.b.writeVar(equal, self.b.current_block, same);
    try self.b.writeVar(index, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
    try self.b.branch(same, check, done);
    try self.b.sealBlock(check);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return self.b.readVar(equal, done);
}

pub fn arrayEachRef(self: *FnLowerer, recv: Val, array: TypeId, mutable: bool) !Val {
    const elem = self.tctx.types.items(.a)[array];
    const n = self.tctx.types.items(.b)[array];
    const reference = try self.tctx.internRef(self.gpa, elem, mutable);
    const ty = try self.tctx.internArray(self.gpa, reference, n);
    const slot = try self.emitEntryAlloca(@max(self.tctx.layoutOf(ty).size, 8), 8);
    if (n != 0) {
        const src = try self.loadThroughRefs(recv);
        const index = self.allocVarId();
        const body = try self.b.createBlock();
        const done = try self.b.createBlock();
        try self.b.writeVar(index, self.b.current_block, try self.b.constU64(0));
        try self.b.jump(body);
        self.b.switchToBlock(body);
        const i = try self.b.readVar(index, body);
        const ptr = try self.b.gep(src.val, i, @max(self.tctx.layoutOf(elem).size, 1));
        try self.b.store64(try self.b.gep(slot, i, 8), ptr, 0);
        const next = try self.b.add(i, try self.b.constU64(1));
        try self.b.writeVar(index, body, next);
        try self.b.branch(try self.b.cmp(.cmp_ult, next, try self.b.constU64(n)), body, done);
        try self.b.sealBlock(body);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
    }
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

// Stop at the first non-ASCII byte, or the first Unicode scalar in the supplied set.
pub fn scanBytes(self: *FnLowerer, view: Val, chars: ?Val) anyerror!Val {
    const b = &self.b;
    const check = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const index = self.allocVarId();
    try b.writeVar(index, b.current_block, try b.constU64(0));
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.readVar(index, check);
    const more = try b.cmp(.cmp_ult, i, view.len);
    try b.branch(more, body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const ptr = try b.gep(view.val, i, 1);
    if (chars) |set| {
        const scalar = try self.readScalarAt(ptr);
        const hit = try self.sequenceContains(set, typeck.TY_CHAR, scalar.ch);
        try b.writeVar(index, b.current_block, try b.add(i, scalar.width));
        try b.branch(hit.val, done, check);
    } else {
        try b.writeVar(index, body, try b.add(i, try b.constU64(1)));
        try b.branch(try b.cmp(.cmp_ult, try b.load8(ptr, 0), try b.constU64(128)), check, done);
    }
    try b.sealBlock(check);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (chars != null) more else try b.cmp(.cmp_eq, i, view.len) };
}

// In a fallible initializer the next call can constrain the array through
// a local callable's bound inputs, which free-function lookup cannot see.
pub fn conversionHint(self: *FnLowerer, call: NodeIndex, hint: TypeId, source: TypeId) !TypeId {
    const tc = self.tctx;
    const ok = if (tc.types.items(.tag)[hint] == .result_ty) tc.types.items(.a)[hint] else hint;
    if (ok != typeck.TY_ERROR) return hint;
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    // Nodes are emitted in postorder. Only consider a direct initializer
    // chain and statements in the same enclosing block.
    var init = call;
    for (call + 1..tags.len) |i| {
        const node: NodeIndex = @intCast(i);
        switch (tags[i]) {
            .expr_try, .expr_paren, .expr_method_call => if (lhs[i] == init) {
                init = node;
            },
            .stmt_let => {
                const info = a.letInfo(node);
                if (info.init_expr != init) continue;
                const sym = try self.bindingSym(info.pat);
                if (sym == .empty) return hint;
                for (i + 1..tags.len) |j| {
                    if (tags[j] != .expr_block) continue;
                    const stmts = a.extra_data.items[lhs[j]..a.nodes.items(.rhs)[j]];
                    const index = std.mem.indexOfScalar(NodeIndex, stmts, node) orelse continue;
                    const rest = stmts[index + 1 ..];
                    if (try self.inferLocalUses(sym, .other, rest, &.{})) |ty| {
                        if (if (tc.isInt(source)) tc.isInt(ty) else tc.types.items(.tag)[ty] == .array) return ty;
                    }
                    if (tc.isInt(source)) {
                        // A default method may pass the converted value to
                        // another method on Self (including primitive Self).
                        if (self.item_id >= self.res.items.len or self.macro_ast != null) return hint;
                        const trait = self.res.items.items(.trait_name)[self.item_id];
                        if (trait == .empty) return hint;
                        for (rest) |stmt| {
                            if (tags[stmt] != .stmt_let) break;
                            const next = a.letInfo(stmt);
                            var use = next.init_expr;
                            if (use >= tags.len) break;
                            if (tags[use] == .expr_try) use = lhs[use];
                            if (tags[use] != .expr_method_call) break;
                            const receiver = try self.localPathSym(lhs[use]);
                            if (receiver == .empty or !std.mem.eql(u8, self.ws.interner.get(receiver), "self")) break;
                            const method = self.ws.interner.lookup(self.tokSlice(a.nodes.items(.main_tok)[use])) orelse break;
                            const item = self.res.trait_methods.get(.{ .owner_type = trait, .method_name = method }) orelse break;
                            const params = tc.fnSigParams(tc.fn_sigs.get(item) orelse break);
                            for (a.methodCallArgs(use), 1..) |arg, k| {
                                if (k < params.len and try self.localPathSym(arg) == sym and tc.isInt(params[k].ty)) return params[k].ty;
                            }
                            if (try self.bindingSym(next.pat) == sym) break;
                        }
                        return hint;
                    }
                    for (rest) |stmt| {
                        if (tags[stmt] == .stmt_let and try self.bindingSym(a.letInfo(stmt).pat) == sym) break;
                        if (tags[stmt] != .stmt_expr and tags[stmt] != .stmt_expr_semi) continue;
                        const use = lhs[stmt];
                        if (tags[use] != .expr_call) continue;
                        const local = self.lookupLocal(try self.localPathSym(lhs[use])) orelse continue;
                        const ty = tc.derefAll(local.ty);
                        const start = tc.types.items(.a)[ty];
                        for (a.callArgs(use), 0..) |arg, k| {
                            if (try self.localPathSym(arg) != sym) continue;
                            const input = switch (tc.types.items(.tag)[ty]) {
                                .closure_ty => blk: {
                                    const record = &self.out.closures.items[start];
                                    if (k >= record.bound_inputs.len) continue;
                                    if (record.bound_inputs[k] != typeck.TY_ERROR) break :blk record.bound_inputs[k];
                                    if (record.parse_target != null or tc.types.items(.tag)[source] != .vec_ty) continue;
                                    const ast = record.macro_ast orelse &self.ws.files.items(.ast)[record.file_id];
                                    const params = ast.closureInfo(record.node);
                                    if (k >= params.param_count) continue;
                                    const pat = params.param_pairs[2 * k];
                                    if (ast.nodes.items(.tag)[pat] != .pat_slice) continue;
                                    const pats = ast.extra_data.items[ast.nodes.items(.lhs)[pat]..ast.nodes.items(.rhs)[pat]];
                                    for (pats) |p| {
                                        if (ast.nodes.items(.tag)[p] == .pat_rest) break;
                                    } else return tc.internArray(self.gpa, tc.types.items(.a)[source], @intCast(pats.len));
                                    continue;
                                },
                                .fn_ptr => if (k < tc.types.items(.b)[ty]) tc.extra_types.items[start + 1 + k] else continue,
                                else => continue,
                            };
                            if (tc.types.items(.tag)[input] == .array) return input;
                        }
                    }
                    return hint;
                }
                return hint;
            },
            else => {},
        }
    }
    return hint;
}
