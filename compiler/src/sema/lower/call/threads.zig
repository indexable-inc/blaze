const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const substWithUses = root.substWithUses;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const resolveLowerTypeInAst = root.resolveLowerTypeInAst;
const typeHasUnknown = @import("inference.zig").typeHasUnknown;
const InferenceContext = @import("inference.zig").InferenceContext;
const InferredBinding = @import("inference.zig").InferredBinding;

pub fn threadBuilderSpawn(self: *FnLowerer, node: NodeIndex) anyerror!?Val {
    const a = self.ast();
    const nodes = a.nodes;
    if (!std.mem.eql(u8, self.tokSlice(nodes.items(.main_tok)[node]), "spawn") or a.methodCallArgs(node).len != 1) return null;
    var builder = nodes.items(.lhs)[node];
    var name: ?NodeIndex = null;
    if (nodes.items(.tag)[builder] == .expr_method_call and
        std.mem.eql(u8, self.tokSlice(nodes.items(.main_tok)[builder]), "name") and a.methodCallArgs(builder).len == 1)
    {
        name = a.methodCallArgs(builder)[0];
        builder = nodes.items(.lhs)[builder];
    }
    if (nodes.items(.tag)[builder] != .expr_call or a.callArgs(builder).len != 0) return null;
    const ctor = nodes.items(.lhs)[builder];
    if (nodes.items(.tag)[ctor] != .expr_path) return null;
    const path = self.collectPathSegments(nodes.items(.lhs)[ctor], nodes.items(.rhs)[ctor]);
    if (path.len < 2 or !std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "new") or try self.scopedOwner(path) != null) return null;
    if (self.importedOwner(path)) |alias| {
        if (!std.mem.eql(u8, self.ws.interner.get(alias.namespace), "thread") or
            !std.mem.eql(u8, self.ws.interner.get(alias.name), "Builder")) return null;
    } else {
        if (path.len != 3 and !(path.len == 4 and std.mem.eql(u8, self.tokSlice(path.toks[0]), "std"))) return null;
        if (!std.mem.eql(u8, self.tokSlice(path.toks[path.len - 3]), "thread") or
            !std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "Builder")) return null;
    }
    // Evaluate the argument before capturing the closure.
    if (name) |arg| {
        const string = try self.tctx.internString(self.gpa);
        const value = try self.lowerExprWithHint(arg, string);
        if (value.ty != string) return error.UnsupportedConstruct;
        try self.dropValue(value);
    }
    return try @import("../stdlib.zig").ioOk(self, try @import("../stdlib.zig").spawnThread(self, a.methodCallArgs(node)[0]));
}

// Compare the complemented integer before the public payload.
pub fn inferChannelElement(self: *FnLowerer, call: NodeIndex) anyerror!TypeId {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    const main = a.nodes.items(.main_tok);
    var decl: NodeIndex = 0;
    while (decl < tags.len) : (decl += 1) {
        if (tags[decl] != .stmt_let) continue;
        var init = a.letInfo(decl).init_expr;
        while (init != parser.null_node and tags[init] == .expr_paren) init = lhs[init];
        if (init == call) break;
    }
    if (decl == tags.len) return typeck.TY_ERROR;
    const info = a.letInfo(decl);
    if (info.pat == parser.null_node or tags[info.pat] != .pat_tuple) return typeck.TY_ERROR;
    const pair = a.extra_data.items[lhs[info.pat]..rhs[info.pat]];
    if (pair.len != 2) return typeck.TY_ERROR;
    const sender = try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, pair[0]);
    const receiver = try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, pair[1]);
    var end: NodeIndex = 0;
    while (end < tags.len) : (end += 1) {
        if (tags[end] != .expr_block) continue;
        const stmts = a.extra_data.items[lhs[end]..rhs[end]];
        if (std.mem.indexOfScalar(NodeIndex, stmts, decl) == null) continue;
        const tail = stmts[stmts.len - 1];
        if (tags[tail] == .stmt_expr and receiver != .empty and try self.localPathSym(lhs[tail]) == receiver) {
            if (self.tctx.channelElem(self.abi.ret_ty)) |elem| return elem;
        }
        break;
    }
    if (end == tags.len or sender == .empty) return typeck.TY_ERROR;

    // Visit declarations and sends in source order, including closure bodies.
    const tokens = self.lexed().tokens.items(.tag);
    var limit = main[decl];
    var depth: usize = 0;
    while (limit < tokens.len) : (limit += 1) {
        if (tokens[limit] == .l_brace) depth += 1;
        if (tokens[limit] == .r_brace) {
            if (depth == 0) break;
            depth -= 1;
        }
    }
    var events: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer events.deinit(self.gpa);
    for (tags, 0..) |tag, i| {
        if ((tag == .stmt_let or tag == .expr_method_call) and main[i] > main[decl] and main[i] < limit)
            try events.append(self.gpa, @intCast(i));
    }
    std.mem.sort(NodeIndex, events.items, main, struct {
        fn before(toks: []const u32, x: NodeIndex, y: NodeIndex) bool {
            return toks[x] < toks[y];
        }
    }.before);
    const ctx: InferenceContext = .{ .macro_ast = self.macro_ast, .self_ty = self.self_ty, .subst = self.subst, .use_aliases = self.use_aliases };
    var bindings: std.ArrayListUnmanaged(InferredBinding) = .empty;
    defer bindings.deinit(self.gpa);
    var cursor = main[decl];
    var scopes: std.ArrayListUnmanaged(usize) = .empty;
    defer scopes.deinit(self.gpa);
    for (events.items) |i| {
        while (cursor < main[i]) : (cursor += 1) {
            if (tokens[cursor] == .l_brace) try scopes.append(self.gpa, bindings.items.len);
            if (tokens[cursor] == .r_brace) {
                if (scopes.pop()) |mark| bindings.shrinkRetainingCapacity(mark);
            }
        }
        if (tags[i] == .stmt_let) {
            const local = a.letInfo(i);
            const name = try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, local.pat);
            if (name == .empty) continue;
            const ty = if (local.ty != parser.null_node)
                try resolveLowerTypeInAst(a, self.gpa, self.ws, self.res, self.tctx, self.file_id, local.ty, &substWithUses(ctx.subst, &ctx.use_aliases))
            else
                try self.inferAstExprType(self.file_id, local.init_expr, &ctx, &bindings);
            try self.inferBindings(self.file_id, self.macro_ast, local.pat, ty, &bindings);
            continue;
        }
        if (tags[i] != .expr_method_call or !std.mem.eql(u8, self.tokSlice(main[i]), "send") or
            try self.localPathSym(lhs[i]) != sender) continue;
        const args = a.methodCallArgs(i);
        if (args.len != 1) continue;
        for (bindings.items) |binding| {
            if (binding.name == sender) break;
        } else {
            const ty = try self.inferAstExprType(self.file_id, args[0], &ctx, &bindings);
            if (ty != typeck.TY_VOID and !typeHasUnknown(self.tctx, ty)) return ty;
        }
    }
    return typeck.TY_ERROR;
}

pub fn lowerThreadScope(self: *FnLowerer, callback: NodeIndex, scope_ty: TypeId, hint_ty: TypeId) anyerror!Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const queue = try self.emitEntryAlloca(16, 8);
    try b.store64(queue, zero, 0);
    try b.store64(queue, queue, 8);
    var scope = FnLowerer.ThreadScope{ .queue = queue };
    defer scope.signatures.deinit(self.gpa);
    const previous = self.thread_scope;
    self.thread_scope = &scope;
    defer self.thread_scope = previous;
    const result = try self.invokeInlineCallable(callback, .{
        .kind = .scalar,
        .ty = try self.tctx.internRef(self.gpa, scope_ty, false),
        .val = queue,
    }, hint_ty);
    if (scope.signatures.items.len == 0 or self.isTerminated()) return result;

    const head = try b.createBlock();
    const inspect = try b.createBlock();
    const dispatch = try b.createBlock();
    const advance = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const entry = try b.load64(queue, 0);
    try b.branch(try b.cmp(.cmp_eq, entry, zero), done, inspect);
    b.switchToBlock(inspect);
    try b.sealBlock(inspect);
    const state = try b.load64(entry, 8);
    const joined = try b.gep(state, try b.constU64(@import("../stdlib.zig").ThreadBlock.joined_off), 1);
    try b.branch(try b.cmp(.cmp_eq, try b.atomicLoad(.u64, joined), try b.constU64(1)), advance, dispatch);
    b.switchToBlock(dispatch);
    try b.sealBlock(dispatch);
    const site = try b.load64(entry, 24);
    for (scope.signatures.items, 0..) |ty, i| {
        const run = try b.createBlock();
        const next = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, site, try b.constU64(i)), run, next);
        b.switchToBlock(run);
        try b.sealBlock(run);
        _ = try self.emitFnPointerCall(.{ .kind = .dyn_obj, .ty = ty, .val = try b.load64(state, 0), .len = try b.load64(entry, 16) }, &.{});
        try b.jump(advance);
        b.switchToBlock(next);
        try b.sealBlock(next);
    }
    try b.jump(advance);
    b.switchToBlock(advance);
    try b.sealBlock(advance);
    try b.store64(queue, try b.load64(entry, 0), 0);
    _ = try b.call(try self.helper(.box_free), .void, &.{entry});
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}
