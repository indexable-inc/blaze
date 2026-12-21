const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const typeck = root.typeck;
const SymId = root.SymId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const CaptureField = root.CaptureField;
const Val = root.Val;
const pairKind = root.pairKind;
const FnLowerer = root.FnLowerer;
const InferredBinding = FnLowerer.InferredBinding;
const collectIdentRefsInSubtree = root.collectIdentRefsInSubtree;

/// Lowers a closure expression into a zero-cost stack-allocated environment struct!
pub fn lowerClosureExpr(self: *FnLowerer, closure_node: NodeIndex) anyerror!Val {
    try self.out.prepareClosure(self.gpa);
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
        if (!cf.by_slot_ptr) try self.consumeBinding(self.localIndex(cf.name) orelse return error.UnknownVariable);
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

// A spawned FnOnce owns its environment. Register moved pipe ends with
// ordinary scope cleanup so early returns close them, but moves disarm it.
fn trackOwnedCaptures(self: *FnLowerer, captures: []const CaptureField) !void {
    const first = self.locals.items.len - captures.len;
    for (captures, first..) |capture, index| {
        if (capture.by_slot_ptr) continue;
        inline for ([_]root.resolve.HostType{ .ChildStdin, .ChildStdout, .ChildStderr }) |stream| {
            if (self.tctx.hostType(stream) == capture.ty) {
                try self.held_locks.append(self.gpa, .{
                    .slot = self.locals.items[index].slot_a,
                    .file_offset = 0,
                    .binding = index,
                    .depth = self.loops.items.len,
                    .drop_ty = capture.ty,
                });
            }
        }
    }
}

pub fn bindEnvironment(lowerer: *FnLowerer, spec: root.MonoFnSpec, captures: []const CaptureField) !void {
    const abi = lowerer.abi;
    const tctx = lowerer.tctx;
    // Materialize ALL incoming SSA params first (contiguous at entry before any env loads).
    const incoming = try abi.incoming(&lowerer.b);
    var ssa_p: u8 = 0;
    if (abi.has_sret) {
        lowerer.sret_ptr = incoming[ssa_p];
        ssa_p += 1;
    }

    const first_arg: usize = @intFromBool(spec.param_len != 0 and spec.params[0].is_self);
    const env_ptr = if (first_arg != 0) incoming[ssa_p] else root.NONE;
    ssa_p += @intCast(first_arg);

    var explicit_p_a: [root.max_params]root.ValueId = @splat(root.NONE);
    var explicit_p_b: [root.max_params]root.ValueId = @splat(root.NONE);
    for (spec.params[first_arg..spec.param_len], 0..) |p, pi| {
        if (p.ty == typeck.TY_VOID) continue;
        if (root.isPairType(tctx, p.ty)) {
            explicit_p_a[pi] = incoming[ssa_p];
            explicit_p_b[pi] = incoming[ssa_p + 1];
            ssa_p += 2;
        } else {
            explicit_p_a[pi] = incoming[ssa_p];
            ssa_p += 1;
        }
    }

    lowerer.b.switchToBlock(lowerer.body_entry);
    try lowerer.bindCaptures(env_ptr, captures);
    if (spec.closure_abi == .owned_environment) try trackOwnedCaptures(lowerer, captures);

    // Bind the argument as a pattern even when its ABI is a scalar (&tuple).
    for (spec.params[first_arg..spec.param_len], 0..) |p, pi| {
        if (p.ty == typeck.TY_VOID) {
            try lowerer.bindClosureArgument(p.pat_node, .{ .kind = .void_val, .ty = p.ty }, p.ty);
            continue;
        }
        const arg = Val{
            .ty = p.ty,
            .kind = if (root.isPairType(tctx, p.ty)) pairKind(tctx, p.ty) else if (tctx.isAggregate(p.ty)) .agg_ptr else .scalar,
            .val = explicit_p_a[pi],
            .len = explicit_p_b[pi],
        };
        try lowerer.bindClosureArgument(p.pat_node, arg, p.ty);
    }
}
