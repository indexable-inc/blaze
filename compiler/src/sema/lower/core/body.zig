const lower = @import("../../lower.zig");
const std = lower.std;
const Allocator = lower.Allocator;
const parser = lower.parser;
const ssa = lower.ssa;
const workspace = lower.workspace;
const resolve = lower.resolve;
const typeck = lower.typeck;
const SymId = lower.SymId;
const FileId = lower.FileId;
const NodeIndex = lower.NodeIndex;
const TypeId = lower.TypeId;
const ValueId = lower.ValueId;
const IrType = lower.IrType;
const NONE = lower.NONE;
const LowerOptions = lower.LowerOptions;
const MonoFnSpec = lower.MonoFnSpec;
const max_params = lower.max_params;
const max_ssa_params = lower.max_ssa_params;
const pack_index = lower.pack_index;
const FnAbi = lower.FnAbi;
const LoweredModule = lower.LoweredModule;
const Val = lower.Val;
const isPairType = lower.isPairType;
const pairKind = lower.pairKind;
const pairLocal = lower.pairLocal;
const isPtrType = lower.isPtrType;
const FnLowerer = lower.FnLowerer;
const FnScratch = @import("driver.zig").FnScratch;
const rememberBinding = @import("locals.zig").rememberBinding;

// ============================================================================
// AST Pre-Scan for Captured and Borrowed Locals
// ============================================================================

pub fn collectSlotLocalsInBody(
    gpa: Allocator,
    ws: *workspace.Workspace,
    file_id: FileId,
    ast: *const parser.Ast,
    body_node: NodeIndex,
    out: *std.AutoHashMapUnmanaged(SymId, void),
) Allocator.Error!void {
    var stack: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer stack.deinit(gpa);
    var mutated: SymSet = .empty;
    defer mutated.deinit(gpa);
    try walkSlotLocals(gpa, ws, file_id, ast, body_node, out, &mutated, &stack);
}

const SymSet = std.AutoHashMapUnmanaged(SymId, void);

fn scanFunction(l: *FnLowerer, body: NodeIndex) !void {
    const out = l.out;
    const syms = &out.body_scan_syms;
    if (out.body_scan_cache.get(l.item_id)) |span| {
        for (syms.items[span.slot_start..][0..span.slot_len]) |sym| try l.slot_locals.put(l.gpa, sym, {});
        for (syms.items[span.mut_start..][0..span.mut_len]) |sym| try l.mutated_locals.put(l.gpa, sym, {});
        return;
    }
    try walkSlotLocals(l.gpa, l.ws, l.file_id, l.ast(), body, &l.slot_locals, &l.mutated_locals, &l.node_stack);
    const start: u32 = @intCast(syms.items.len);
    inline for (.{ &l.slot_locals, &l.mutated_locals }) |set| {
        var keys = set.keyIterator();
        while (keys.next()) |k| try syms.append(l.gpa, k.*);
    }
    try out.body_scan_cache.put(l.gpa, l.item_id, .{ .slot_start = start, .slot_len = l.slot_locals.count(), .mut_start = start + l.slot_locals.count(), .mut_len = l.mutated_locals.count() });
}

fn walkSlotLocals(
    gpa: Allocator,
    ws: *workspace.Workspace,
    file_id: FileId,
    ast: *const parser.Ast,
    body_node: NodeIndex,
    out: *SymSet,
    mutated: *SymSet,
    stack: *std.ArrayListUnmanaged(NodeIndex),
) Allocator.Error!void {
    if (body_node == parser.null_node) return;
    const lexed = &ws.files.items(.lexed)[file_id];
    const tags = ast.nodes.items(.tag);
    const lhss = ast.nodes.items(.lhs);
    const rhss = ast.nodes.items(.rhs);

    const start = stack.items.len;
    try stack.append(gpa, body_node);

    while (stack.items.len > start) {
        const n = stack.pop().?;
        if (n == parser.null_node or n >= tags.len) continue;
        const tag = tags[n];
        const src_bytes = ws.files.items(.src)[file_id];
        if (tag == .expr_assign or tag == .expr_method_call or (tag == .expr_unary and lexed.tokens.items(.tag)[ast.nodes.items(.main_tok)[n]] == .amp)) {
            var operand = lhss[n];
            while (operand < tags.len and tags[operand] == .expr_paren) operand = lhss[operand];
            if (operand < tags.len and tags[operand] == .expr_path and rhss[operand] == lhss[operand] + 1) {
                const method = if (tag == .expr_method_call) resolve.tokText(src_bytes, lexed, ast.nodes.items(.main_tok)[n]) else "";
                const reader = tag == .expr_method_call and (std.meta.stringToEnum(FnLowerer.ReadOp, method) != null or std.mem.eql(u8, method, "by_ref"));
                const writes = tag == .expr_assign or reader or std.mem.eql(u8, method, "set_ip") or std.mem.eql(u8, method, "set_port");
                if (writes or tag == .expr_unary) {
                    const sym = try ws.interner.intern(gpa, resolve.tokText(src_bytes, lexed, lhss[operand]));
                    if (writes) try mutated.put(gpa, sym, {});
                    if (reader or tag == .expr_unary) try out.put(gpa, sym, {});
                }
            } else if (tag == .expr_assign) try collectIdentRefsInSubtree(gpa, ws, file_id, ast, operand, mutated);
        }
        if (tag == .pat_or or tag == .expr_macro_call) try collectIdentRefsInSubtree(gpa, ws, file_id, ast, n, mutated);
        if (tag == .pat_or) continue;
        if (tag == .stmt_let) {
            const info = ast.letInfo(n);
            if (info.init_expr == parser.null_node) try collectIdentRefsInSubtree(gpa, ws, file_id, ast, info.pat, mutated);
        }
        if (tag == .expr_macro_call) {
            // Macro arguments are parsed lazily. Discover borrows before
            // allocating locals so &mut inside an assertion names real storage.
            const end = rhss[n];
            var bang = ast.nodes.items(.main_tok)[n];
            const tokens = lexed.tokens.items(.tag);
            while (bang < end and tokens[bang] != .bang) bang += 1;
            if (bang + 3 >= end) continue;
            const args = tokens[bang + 2 .. end - 1];
            // write! implicitly mutably borrows a bare destination, including
            // scalar enums whose updated discriminant must survive the call.
            if (bang > 0 and args.len > 0 and args[0] == .ident and (args.len == 1 or args[1] == .comma)) {
                const src = ws.files.items(.src)[file_id];
                const macro_name = resolve.tokText(src, lexed, bang - 1);
                if (std.mem.eql(u8, macro_name, "write") or std.mem.eql(u8, macro_name, "writeln"))
                    try out.put(gpa, try ws.interner.intern(gpa, resolve.tokText(src, lexed, bang + 2)), {});
            }
            if (std.mem.indexOfScalar(@TypeOf(tokens[0]), args, .amp) == null) continue;
            var parsed = try parser.parseExprsFromTokens(gpa, ws.files.items(.src)[file_id], &lexed.tokens, bang + 2, end - 1, &ast.cfg_env);
            defer parsed.deinit(gpa);
            if (parsed.ast.summary.error_count != 0) {
                try collectIdentRefsInSubtree(gpa, ws, file_id, ast, n, out);
                continue;
            }
            for (parsed.args.items) |arg|
                try walkSlotLocals(gpa, ws, file_id, &parsed.ast, arg, out, mutated, stack);
            continue;
        }
        if (tag == .expr_closure) {
            const cinfo = ast.closureInfo(n);
            try collectIdentRefsInSubtree(gpa, ws, file_id, ast, cinfo.body, out);
            continue;
        }
        try pushNodeChildren(gpa, ast, n, lhss[n], rhss[n], stack);
    }
}

pub fn collectIdentRefsInSubtree(
    gpa: Allocator,
    ws: *workspace.Workspace,
    file_id: FileId,
    ast: *const parser.Ast,
    root_node: NodeIndex,
    out: *std.AutoHashMapUnmanaged(SymId, void),
) Allocator.Error!void {
    if (root_node == parser.null_node) return;
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tags = ast.nodes.items(.tag);
    const lhss = ast.nodes.items(.lhs);
    const rhss = ast.nodes.items(.rhs);
    const tok_tags = lexed.tokens.items(.tag);

    var stack: std.ArrayListUnmanaged(NodeIndex) = .empty;
    defer stack.deinit(gpa);
    try stack.append(gpa, root_node);

    while (stack.items.len > 0) {
        const n = stack.pop().?;
        if (n == parser.null_node or n >= tags.len) continue;
        const tag = tags[n];
        if (tag == .pat_ident or tag == .pat_field or tag == .pat_tuple_struct or tag == .pat_struct) {
            try out.put(gpa, try ws.interner.intern(gpa, resolve.tokText(src, lexed, ast.nodes.items(.main_tok)[n])), {});
        }
        if (tag == .expr_path) {
            const t = lhss[n];
            const e = rhss[n];
            if (t < e and t < tok_tags.len and tok_tags[t].isAnyKeywordOrIdent()) {
                const sym = try ws.interner.intern(gpa, resolve.tokText(src, lexed, t));
                try out.put(gpa, sym, {});
            }
            continue;
        }
        if (tag == .expr_struct_field and rhss[n] == parser.null_node) {
            const sym = try ws.interner.intern(gpa, resolve.tokText(src, lexed, ast.nodes.items(.main_tok)[n]));
            try out.put(gpa, sym, {});
            continue;
        }
        if (tag == .expr_macro_call or tag == .pat_path) {
            var t = lhss[n];
            const e = rhss[n];
            while (t < e and t < tok_tags.len) : (t += 1) {
                if (tok_tags[t].isIdentLike()) {
                    const sym = try ws.interner.intern(gpa, resolve.tokText(src, lexed, t));
                    try out.put(gpa, sym, {});
                }
            }
            continue;
        }
        try pushNodeChildren(gpa, ast, n, lhss[n], rhss[n], &stack);
    }
}

pub fn pushNodeChildren(
    gpa: Allocator,
    ast: *const parser.Ast,
    n: NodeIndex,
    lhs: u32,
    rhs: u32,
    stack: *std.ArrayListUnmanaged(NodeIndex),
) Allocator.Error!void {
    switch (ast.nodes.items(.tag)[n]) {
        .pat_tuple, .pat_slice, .pat_tuple_struct, .pat_struct, .expr_block, .expr_array, .expr_tuple, .expr_if, .expr_match, .expr_for, .expr_struct_lit => {
            if (lhs <= rhs and rhs <= ast.extra_data.items.len) {
                try stack.appendSlice(gpa, ast.extra_data.items[lhs..rhs]);
            }
        },
        .expr_call, .expr_method_call => {
            try stack.append(gpa, lhs);
            const args = ast.callArgs(n);
            try stack.appendSlice(gpa, args);
        },
        .stmt_let => {
            const info = ast.letInfo(n);
            if (info.else_block != parser.null_node) try stack.append(gpa, info.else_block);
            try stack.append(gpa, info.pat);
            try stack.append(gpa, info.init_expr);
        },
        .expr_closure => {
            try stack.append(gpa, rhs);
        },
        .expr_match_arm => {
            try stack.append(gpa, lhs);
            try stack.append(gpa, rhs);
            if (ast.match_arm_guards.count() != 0) {
                if (ast.match_arm_guards.get(n)) |g| try stack.append(gpa, g);
            }
        },
        .pat_or, .expr_binary, .expr_assign, .expr_index, .expr_array_repeat, .expr_while, .expr_let_cond, .expr_range => {
            try stack.append(gpa, lhs);
            try stack.append(gpa, rhs);
        },
        .pat_ident, .pat_field, .pat_ref, .expr_unary, .expr_cast, .expr_field, .expr_paren, .expr_try, .expr_return, .expr_break, .expr_loop, .expr_unsafe_block, .expr_const_block, .expr_try_block, .stmt_expr, .stmt_expr_semi => {
            try stack.append(gpa, lhs);
        },
        .expr_struct_field => {
            try stack.append(gpa, rhs);
        },
        else => {},
    }
}

// ============================================================================
// Function & Closure Entry Builders
// ============================================================================

pub fn buildParamIrTypes(tctx: *const typeck.TypeContext, spec: *const MonoFnSpec, abi: FnAbi) [max_ssa_params]IrType {
    var param_ir_types: [max_ssa_params]IrType = @splat(.void);
    var p_idx: usize = 0;
    if (abi.has_sret) {
        param_ir_types[p_idx] = .ptr;
        p_idx += 1;
    }
    for (spec.params[0..spec.param_len]) |p| {
        if (p.ty == typeck.TY_VOID) continue;
        if (isPairType(tctx, p.ty)) {
            param_ir_types[p_idx] = if (tctx.isInt128(p.ty)) .u64 else .ptr;
            param_ir_types[p_idx + 1] = if (tctx.isFatDyn(p.ty)) .ptr else .u64;
            p_idx += 2;
        } else {
            param_ir_types[p_idx] = if (isPtrType(tctx, p.ty) or tctx.isAggregate(p.ty)) .ptr else .u64;
            p_idx += 1;
        }
    }
    if (abi.needsPack()) param_ir_types[pack_index] = .ptr;
    return param_ir_types;
}

pub fn lowerFunctionBody(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    spec: MonoFnSpec,
    abi: FnAbi,
    opts: LowerOptions,
    scratch: *FnScratch,
) !void {
    const fi = spec.file_id;
    const node = res.items.items(.ast_node)[spec.item_id];
    const name_sym = res.items.items(.name)[spec.item_id];
    const param_ir_types = buildParamIrTypes(tctx, &spec, abi);

    var lowerer = FnLowerer{
        .gpa = gpa,
        .ws = ws,
        .res = res,
        .tctx = tctx,
        .out = out,
        .opts = opts,
        .file_id = fi,
        .scope = res.items.items(.scope)[spec.item_id],
        .item_id = spec.item_id,
        .self_ty = spec.self_ty,
        .subst = spec.subst,
        .abi = abi,
        .b = .{ .allocator = gpa, .name = "" },
        .alloca_blk = 0,
        .body_entry = 1,
    };
    defer lowerer.deinit();
    scratch.builder = try ssa.SsaBuilder.init(scratch.arena.allocator(), ws.interner.get(name_sym), param_ir_types[0..abi.physicalCount()], abi.ssa_ret_type);
    scratch.exchange(&lowerer);
    defer scratch.exchange(&lowerer);
    errdefer lowerer.reportLocation(node);

    if (res.declaring_block.get(spec.item_id)) |block| try lowerer.bindEnclosingItems(block);
    const finfo = lowerer.ast().fnInfo(node);
    try scanFunction(&lowerer, finfo.body);

    const alloca_blk = try lowerer.b.createBlock();
    const body_entry = try lowerer.b.createBlock();
    lowerer.alloca_blk = alloca_blk;
    lowerer.body_entry = body_entry;
    lowerer.b.switchToBlock(alloca_blk);
    try lowerer.b.sealBlock(alloca_blk);

    const incoming = try abi.incoming(&lowerer.b);
    var ssa_p: u8 = 0;
    if (abi.has_sret) {
        lowerer.sret_ptr = incoming[ssa_p];
        ssa_p += 1;
    }
    // Slice bounds checks can split control flow. Keep the allocation block
    // open and continue lowering the body where pattern binding leaves off.
    lowerer.b.switchToBlock(body_entry);
    for (spec.params[0..spec.param_len]) |p| {
        if (p.ty == typeck.TY_VOID) {
            // Unit has a source binding but consumes no ABI argument.
            try lowerer.bindVal(p.name, .{ .kind = .void_val, .ty = p.ty }, p.ty);
            continue;
        }
        if (p.pat_node != parser.null_node and lowerer.ast().nodes.items(.tag)[p.pat_node] != .pat_ident) {
            const pair = isPairType(tctx, p.ty);
            const param_val = Val{
                .kind = if (pair) pairKind(tctx, p.ty) else if (tctx.isAggregate(p.ty)) .agg_ptr else .scalar,
                .ty = p.ty,
                .val = incoming[ssa_p],
                .len = if (pair) incoming[ssa_p + 1] else NONE,
            };
            ssa_p += if (pair) @as(u8, 2) else 1;
            const first = lowerer.locals.items.len;
            try lowerer.bindPattern(p.pat_node, param_val, p.ty);
            if (!p.self_is_ref) try lowerer.trackBindings(first, true, .parameter);
            continue;
        }
        const flags = if (p.pat_node != parser.null_node) lowerer.ast().nodes.items(.rhs)[p.pat_node] else parser.null_node;
        const needs_slot = lowerer.slot_locals.contains(p.name) or tctx.types.items(.tag)[p.ty] == .box_ty or
            (flags != parser.null_node and flags & 1 != 0);
        const first_param = lowerer.locals.items.len;
        if (isPairType(tctx, p.ty)) {
            const p_val = incoming[ssa_p];
            const l_val = incoming[ssa_p + 1];
            ssa_p += 2;
            if (needs_slot) {
                const slot = try lowerer.emitEntryAlloca(16, 8);
                try lowerer.b.store64(slot, p_val, 0);
                try lowerer.b.store64(slot, l_val, 8);
                try lowerer.locals.append(gpa, .{ .name = p.name, .kind = pairLocal(tctx, p.ty, true), .ty = p.ty, .slot_a = slot });
            } else {
                const pv = lowerer.allocVarId();
                const lv = lowerer.allocVarId();
                try lowerer.b.writeVar(pv, body_entry, p_val);
                try lowerer.b.writeVar(lv, body_entry, l_val);
                try lowerer.locals.append(gpa, .{ .name = p.name, .kind = pairLocal(tctx, p.ty, false), .ty = p.ty, .slot_a = pv, .slot_b = lv });
                rememberBinding(&lowerer, p_val, l_val);
            }
        } else if (tctx.isAggregate(p.ty) and !p.self_is_ref) {
            const p_val = incoming[ssa_p];
            ssa_p += 1;
            try lowerer.locals.append(gpa, .{ .name = p.name, .kind = .agg_slot, .ty = p.ty, .slot_a = p_val });
        } else {
            const p_val = incoming[ssa_p];
            ssa_p += 1;
            if (needs_slot) {
                const slot = try lowerer.emitEntryAlloca(8, 8);
                try lowerer.b.store64(slot, p_val, 0);
                try lowerer.locals.append(gpa, .{ .name = p.name, .kind = .scalar_slot, .ty = p.ty, .slot_a = slot });
            } else {
                const vid = lowerer.allocVarId();
                try lowerer.b.writeVar(vid, body_entry, p_val);
                try lowerer.locals.append(gpa, .{ .name = p.name, .kind = .scalar_var, .ty = p.ty, .slot_a = vid });
                rememberBinding(&lowerer, p_val, NONE);
            }
        }
        if (!p.self_is_ref) try lowerer.trackBindings(first_param, true, .parameter);
    }

    const body_val = try lowerer.lowerBlockWithHint(finfo.body, abi.ret_ty);
    if (!lowerer.isTerminated()) {
        try lowerer.emitReturnVal(body_val);
    }

    lowerer.b.switchToBlock(alloca_blk);
    try lowerer.b.jump(body_entry);
    try lowerer.b.sealBlock(body_entry);
}

pub fn lowerClosureBody(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    spec: MonoFnSpec,
    abi: FnAbi,
    opts: LowerOptions,
    scratch: *FnScratch,
) !void {
    const crec = out.closures.items[spec.closure_id];
    const fi = crec.file_id;
    const param_ir_types = buildParamIrTypes(tctx, &spec, abi);

    var lowerer = FnLowerer{
        .gpa = gpa,
        .ws = ws,
        .res = res,
        .tctx = tctx,
        .out = out,
        .opts = opts,
        .file_id = fi,
        .scope = crec.scope,
        .item_id = NONE,
        .self_ty = spec.self_ty,
        .subst = spec.subst,
        .abi = abi,
        .b = .{ .allocator = gpa, .name = "" },
        .alloca_blk = 0,
        .body_entry = 1,
    };
    defer lowerer.deinit();
    scratch.builder = try ssa.SsaBuilder.init(scratch.arena.allocator(), "__blaze_closure", param_ir_types[0..abi.physicalCount()], abi.ssa_ret_type);
    scratch.exchange(&lowerer);
    defer scratch.exchange(&lowerer);

    lowerer.macro_ast = crec.macro_ast;
    errdefer lowerer.reportLocation(crec.node);
    try lowerer.use_aliases.appendSlice(gpa, crec.use_aliases.items);
    try lowerer.local_glob_enums.appendSlice(gpa, crec.local_glob_enums.items);
    const cinfo = lowerer.ast().closureInfo(crec.node);
    lowerer.closure_body = cinfo.body;
    try walkSlotLocals(gpa, ws, fi, lowerer.ast(), cinfo.body, &lowerer.slot_locals, &lowerer.mutated_locals, &lowerer.node_stack);

    const alloca_blk = try lowerer.b.createBlock();
    const body_entry = try lowerer.b.createBlock();
    lowerer.alloca_blk = alloca_blk;
    lowerer.body_entry = body_entry;
    lowerer.b.switchToBlock(alloca_blk);
    try lowerer.b.sealBlock(alloca_blk);

    // Materialize ALL incoming SSA params first (contiguous at entry before any env loads).
    const incoming = try abi.incoming(&lowerer.b);
    var ssa_p: u8 = 0;
    if (abi.has_sret) {
        lowerer.sret_ptr = incoming[ssa_p];
        ssa_p += 1;
    }

    const first_arg: usize = @intFromBool(spec.param_len != 0 and spec.params[0].is_self);
    const env_ptr = if (first_arg != 0) incoming[ssa_p] else NONE;
    ssa_p += @intCast(first_arg);

    var explicit_p_a: [max_params]ValueId = @splat(NONE);
    var explicit_p_b: [max_params]ValueId = @splat(NONE);
    for (spec.params[first_arg..spec.param_len], 0..) |p, pi| {
        if (p.ty == typeck.TY_VOID) continue;
        if (isPairType(tctx, p.ty)) {
            explicit_p_a[pi] = incoming[ssa_p];
            explicit_p_b[pi] = incoming[ssa_p + 1];
            ssa_p += 2;
        } else {
            explicit_p_a[pi] = incoming[ssa_p];
            ssa_p += 1;
        }
    }

    lowerer.b.switchToBlock(body_entry);
    try lowerer.bindCaptures(env_ptr, crec.captures.items);

    // Bind the argument as a pattern even when its ABI is a scalar (&tuple).
    for (spec.params[first_arg..spec.param_len], 0..) |p, pi| {
        if (p.ty == typeck.TY_VOID) {
            try lowerer.bindClosureArgument(p.pat_node, .{ .kind = .void_val, .ty = p.ty }, p.ty);
            continue;
        }
        const arg = Val{
            .ty = p.ty,
            .kind = if (isPairType(tctx, p.ty)) pairKind(tctx, p.ty) else if (tctx.isAggregate(p.ty)) .agg_ptr else .scalar,
            .val = explicit_p_a[pi],
            .len = explicit_p_b[pi],
        };
        try lowerer.bindClosureArgument(p.pat_node, arg, p.ty);
    }

    const body_val = try lowerer.lowerExprWithHint(cinfo.body, abi.ret_ty);
    try lowerer.consumeLocal(cinfo.body, .move);
    if (!lowerer.isTerminated()) {
        try lowerer.emitReturnVal(try lowerer.coercePair(body_val, abi.ret_ty));
    }

    lowerer.b.switchToBlock(alloca_blk);
    try lowerer.b.jump(body_entry);
    try lowerer.b.sealBlock(body_entry);
}

// ============================================================================
// Literal & Primitive Helpers
// ============================================================================

pub fn intLiteralSuffix(raw: []const u8) ?TypeId {
    if (raw.len < 2) return null;
    switch (raw[raw.len - 1]) {
        '8' => {
            if (std.mem.endsWith(u8, raw, "u128")) return typeck.TY_U128;
            if (std.mem.endsWith(u8, raw, "i128")) return typeck.TY_I128;
            if (std.mem.endsWith(u8, raw, "u8")) return typeck.TY_U8;
            if (std.mem.endsWith(u8, raw, "i8")) return typeck.TY_I8;
        },
        '6' => {
            if (std.mem.endsWith(u8, raw, "u16")) return typeck.TY_U16;
            if (std.mem.endsWith(u8, raw, "i16")) return typeck.TY_I16;
        },
        '2' => {
            if (std.mem.endsWith(u8, raw, "u32")) return typeck.TY_U32;
            if (std.mem.endsWith(u8, raw, "i32")) return typeck.TY_I32;
        },
        '4' => {
            if (std.mem.endsWith(u8, raw, "u64")) return typeck.TY_U64;
            if (std.mem.endsWith(u8, raw, "i64")) return typeck.TY_I64;
        },
        'e' => {
            if (std.mem.endsWith(u8, raw, "usize")) return typeck.TY_USIZE;
            if (std.mem.endsWith(u8, raw, "isize")) return typeck.TY_ISIZE;
        },
        else => return null,
    }
    return null;
}

pub fn inferIntLitType(raw: []const u8, hint_ty: TypeId) TypeId {
    if (intLiteralSuffix(raw)) |ty| return ty;
    if (hint_ty == typeck.TY_U128 or hint_ty == typeck.TY_I128) return hint_ty;
    if (hint_ty >= typeck.TY_U8 and hint_ty <= typeck.TY_ISIZE) return hint_ty;
    return typeck.TY_U64;
}

pub const primitiveFromName = typeck.primitiveFromName;

pub fn parseByteOrCharLit(raw: []const u8) u64 {
    var s = raw;
    if (std.mem.startsWith(u8, s, "b'")) s = s[2..] else if (std.mem.startsWith(u8, s, "'")) s = s[1..];
    if (std.mem.endsWith(u8, s, "'")) s = s[0 .. s.len - 1];
    if (s.len == 0) return 0;
    if (s[0] == '\\' and s.len >= 2) {
        return switch (s[1]) {
            'n' => '\n',
            'r' => '\r',
            't' => '\t',
            '0' => 0,
            '\\' => '\\',
            '\'' => '\'',
            '"' => '"',
            'x' => if (s.len >= 4) (std.fmt.parseInt(u8, s[2..4], 16) catch 0) else 0,
            else => s[1],
        };
    }
    return std.unicode.utf8Decode(s) catch s[0];
}

// Generic arguments live in token spans. Recover tuple boundaries before
// resolving their fields, since the path resolver only handles unit tuples.
pub fn resolveLowerType(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tc: *typeck.TypeContext, fi: FileId, node: NodeIndex, subst: *const typeck.TypeSubst) Allocator.Error!TypeId {
    return resolveLowerTypeInAst(&ws.files.items(.ast)[fi], gpa, ws, res, tc, fi, node, subst);
}

pub fn resolveLowerTypeInAst(ast: *const parser.Ast, gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tc: *typeck.TypeContext, fi: FileId, node: NodeIndex, subst: *const typeck.TypeSubst) Allocator.Error!TypeId {
    const ty = try typeck.resolveTypeInAst(ast, gpa, ws, res, tc, fi, node, subst);
    if (node == parser.null_node) return ty;
    const nodes = &ast.nodes;
    if (nodes.items(.tag)[node] != .ty_path) return ty;
    const tag = tc.types.items(.tag)[ty];
    if (tag != .option_ty and tag != .vec_ty) return ty;
    const tokens = ws.files.items(.lexed)[fi].tokens.items(.tag);
    const saved = nodes.get(node);
    var i = saved.lhs;
    while (i < saved.rhs and tokens[i] != .lt) i += 1;
    if (i + 4 >= saved.rhs or tokens[i + 1] != .l_paren or tokens[saved.rhs - 2] != .r_paren) return ty;
    var fields: std.ArrayListUnmanaged(TypeId) = .empty;
    defer fields.deinit(gpa);
    i += 2;
    var start = i;
    var depth: u32 = 0;
    while (i <= saved.rhs - 2) : (i += 1) {
        if (depth == 0 and (tokens[i] == .comma or tokens[i] == .r_paren)) {
            if (i > start) {
                try fields.append(gpa, try typeck.resolveTypePathTokens(gpa, ws, res, tc, fi, start, i, subst));
            }
            start = i + 1;
        } else switch (tokens[i]) {
            .lt, .l_paren, .l_bracket => depth += 1,
            .gt, .r_paren, .r_bracket => depth -|= 1,
            else => {},
        }
    }
    if (fields.items.len == 0) return ty;
    const tuple = try tc.internTuple(gpa, fields.items);
    return if (tag == .option_ty) tc.internOption(gpa, tuple) else tc.internVec(gpa, tuple);
}
