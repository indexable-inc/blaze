//! Real Rust Flat-SoA AST (`front/parser.zig`) -> Braun Single-Pass SSA (`ir/ssa.zig`) Lowering.
//!
//! Lowers real Rust functions, methods (`impl Type` & `impl Trait for Type`), structs
//! (named & tuple), fixed arrays `[T; N]`, fat slices `&[u8]`/`&str`, `Option<T>`,
//! `Result<T, E>`, `let`/`let mut`, compound assignments (`=`, `+=`, `-=`, `|=`, `&=`, ...),
//! control flow (`if`/`else`/`if let`/`match`/`while`/`loop`/`for ..`/`for ..=`/`break`/`continue`/`return`),
//! arithmetic/bitwise/short-circuit logical ops, casts, `memchr::memchr`, and `SfiAArch64_v1` intrinsics
//! directly into validated columnar SSA ready for `aegraph` optimization and native AArch64 codegen.

const std = @import("std");
const Allocator = std.mem.Allocator;
const cas = @import("../cas.zig");
const lexer = @import("../front/lexer.zig");
const parser = @import("../front/parser.zig");
const ssa = @import("../ir/ssa.zig");
const workspace = @import("workspace.zig");
const resolve = @import("resolve.zig");
const typeck = @import("typeck.zig");

const SymId = cas.SymId;
const ItemId = resolve.ItemId;
const FileId = workspace.FileId;
const NodeIndex = parser.NodeIndex;
const TypeId = typeck.TypeId;
const ValueId = ssa.ValueId;
const BlockId = ssa.BlockId;
const FnId = ssa.FnId;
const VarId = ssa.VarId;
const IrType = ssa.IrType;
const Op = ssa.Op;
const NONE = ssa.NONE;

pub const LowerMode = enum {
    native,
    sfi,
};

pub const LowerOptions = struct {
    mode: LowerMode = .native,
    /// When true, emits a `_zblaze_entry` wrapper function that calls `main()` and
    /// exits cleanly via Darwin `SYS_exit` (syscall 1) for standalone Mach-O executables.
    emit_macho_entry: bool = false,
};

pub const LowerError = error{
    UnsupportedConstruct,
    UnknownFunction,
    UnknownVariable,
    TooManyParams,
    InvalidLiteral,
    NoFunctionsToLower,
    OutOfMemory,
};

pub const LoweredModule = struct {
    module: ssa.Module = .{},
    main_fn: ?FnId = null,
    entry_fn: ?FnId = null,
    fn_by_name: std.AutoHashMapUnmanaged(SymId, FnId) = .empty,
    fn_by_item: std.AutoHashMapUnmanaged(ItemId, FnId) = .empty,
    fn_abis: std.ArrayListUnmanaged(FnAbi) = .empty,

    pub fn deinit(self: *LoweredModule, gpa: Allocator) void {
        self.module.deinit(gpa);
        self.fn_by_name.deinit(gpa);
        self.fn_by_item.deinit(gpa);
        self.fn_abis.deinit(gpa);
    }

    pub fn findFn(self: *const LoweredModule, ws: *const workspace.Workspace, name: []const u8) ?FnId {
        const sym = ws.interner.lookup(name) orelse return null;
        return self.fn_by_name.get(sym);
    }
};

pub const FnAbi = struct {
    item_id: ItemId,
    fn_id: FnId,
    has_sret: bool,
    ret_ty: TypeId,
    ssa_param_count: u8,
    ssa_ret_type: IrType,
};

const ValKind = enum {
    void_val,
    scalar,
    agg_ptr,
    slice,
};

const Val = struct {
    kind: ValKind,
    ty: TypeId,
    val: ValueId = NONE,
    len: ValueId = NONE,
};

const LocalKind = enum {
    scalar_var,
    agg_slot,
    slice_var,
};

const LocalBinding = struct {
    name: SymId,
    kind: LocalKind,
    ty: TypeId,
    /// For `.scalar_var`: Braun `VarId`. For `.agg_slot`: `stack_alloc` `ValueId`. For `.slice_var`: ptr `VarId`.
    slot_a: u32,
    /// For `.slice_var`: len `VarId`.
    slot_b: u32 = NONE,
};

const LoopCtx = struct {
    continue_blk: BlockId,
    break_blk: BlockId,
    break_var: ?VarId,
    break_ty: TypeId,
    has_break_val: bool,
};

pub fn lowerWorkspace(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    opts: LowerOptions,
) !LoweredModule {
    var out: LoweredModule = .{};
    errdefer out.deinit(gpa);

    const kinds = res.items.items(.kind);
    const names = res.items.items(.name);
    const file_ids = res.items.items(.file_id);
    const ast_nodes = res.items.items(.ast_node);

    // Pass 1: Assign dense FnIds and compute ABIs for every function & method with a body.
    var lower_items: std.ArrayListUnmanaged(ItemId) = .empty;
    defer lower_items.deinit(gpa);

    for (res.topo_order.items) |item_id| {
        if (kinds[item_id] != .fn_def and kinds[item_id] != .method_def) continue;
        const fi = file_ids[item_id];
        const node = ast_nodes[item_id];
        const ast = &ws.files.items(.ast)[fi];
        const finfo = ast.fnInfo(node);
        if (finfo.body == parser.null_node) continue;

        const sig = tctx.fn_sigs.get(item_id) orelse continue;
        const abi = computeFnAbi(tctx, item_id, @intCast(lower_items.items.len), sig);
        try lower_items.append(gpa, item_id);
        try out.fn_abis.append(gpa, abi);
        try out.fn_by_item.put(gpa, item_id, abi.fn_id);
        if (kinds[item_id] == .fn_def) {
            if (!out.fn_by_name.contains(names[item_id])) {
                try out.fn_by_name.put(gpa, names[item_id], abi.fn_id);
            }
            if (std.mem.eql(u8, ws.interner.get(names[item_id]), "main")) {
                const is_root = (ws.crates.len > 0 and ws.crates.items(.root_file)[0] == fi);
                if (out.main_fn == null or is_root) {
                    out.main_fn = abi.fn_id;
                }
            }
        }
    }

    if (lower_items.items.len == 0) return error.NoFunctionsToLower;

    // Pass 2: Lower each function body into Braun Single-Pass SSA.
    for (lower_items.items, 0..) |item_id, idx| {
        const abi = out.fn_abis.items[idx];
        const func = try lowerFunction(gpa, ws, res, tctx, &out, item_id, abi, opts);
        const added_id = try out.module.addFunction(gpa, func);
        std.debug.assert(added_id == abi.fn_id);
    }

    // Pass 3: Optionally emit standalone Mach-O `_zblaze_entry` wrapper calling `main()` + Darwin `SYS_exit`.
    if (opts.emit_macho_entry) {
        if (out.main_fn) |main_id| {
            const main_abi = out.fn_abis.items[main_id];
            const entry_fn = try emitMachoEntryWrapper(gpa, tctx, main_id, main_abi);
            out.entry_fn = try out.module.addFunction(gpa, entry_fn);
        }
    } else {
        out.entry_fn = out.main_fn;
    }

    return out;
}

fn computeFnAbi(tctx: *const typeck.TypeContext, item_id: ItemId, fn_id: FnId, sig: typeck.FnSig) FnAbi {
    const ret_ty = sig.ret_ty;
    const has_sret = tctx.isAggregate(ret_ty) or tctx.isFatSlice(ret_ty);
    var pcount: u8 = if (has_sret) 1 else 0;
    for (tctx.fnSigParams(sig)) |p| {
        if (p.ty == typeck.TY_VOID) continue;
        if (tctx.isFatSlice(p.ty)) {
            pcount += 2;
        } else {
            pcount += 1;
        }
    }
    const ssa_ret: IrType = if (has_sret or ret_ty == typeck.TY_VOID or ret_ty == typeck.TY_NEVER)
        .void
    else if (isPtrType(tctx, ret_ty))
        .ptr
    else
        .u64;

    return .{
        .item_id = item_id,
        .fn_id = fn_id,
        .has_sret = has_sret,
        .ret_ty = ret_ty,
        .ssa_param_count = pcount,
        .ssa_ret_type = ssa_ret,
    };
}

fn isPtrType(tctx: *const typeck.TypeContext, ty: TypeId) bool {
    if (ty >= tctx.types.len) return false;
    return switch (tctx.types.items(.tag)[ty]) {
        .ref_imm, .ref_mut, .ptr_const, .ptr_mut => !tctx.isFatSlice(ty),
        else => false,
    };
}

fn emitMachoEntryWrapper(gpa: Allocator, tctx: *typeck.TypeContext, main_id: FnId, main_abi: FnAbi) !ssa.Function {
    const expected_params: u8 = if (main_abi.has_sret) 1 else 0;
    if (main_abi.ssa_param_count != expected_params) return error.UnsupportedConstruct;
    var b = try ssa.SsaBuilder.init(gpa, "_zblaze_entry", &.{}, .u64);
    defer b.deinit();

    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);

    const exit_code = if (main_abi.has_sret) blk: {
        const layout = tctx.layoutOf(main_abi.ret_ty);
        const sret_slot = try b.stackAlloc(@max(layout.size, 8), @max(layout.@"align", 8));
        _ = try b.call(main_id, .void, &.{sret_slot});
        break :blk try b.constU64(0);
    } else if (main_abi.ssa_ret_type == .void) blk: {
        _ = try b.call(main_id, .void, &.{});
        break :blk try b.constU64(0);
    } else blk: {
        break :blk try b.call(main_id, main_abi.ssa_ret_type, &.{});
    };
    _ = try b.syscall(1, &.{exit_code}); // Darwin SYS_exit = 1
    try b.ret(exit_code);
    return b.finish();
}

const FnLowerer = struct {
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    opts: LowerOptions,

    file_id: FileId,
    item_id: ItemId,
    self_ty: TypeId,
    abi: FnAbi,

    b: ssa.SsaBuilder,
    alloca_blk: BlockId,
    body_entry: BlockId,
    sret_ptr: ValueId = NONE,
    next_var_id: VarId = 0,

    locals: std.ArrayListUnmanaged(LocalBinding) = .empty,
    loops: std.ArrayListUnmanaged(LoopCtx) = .empty,

    fn deinit(self: *FnLowerer) void {
        self.b.deinit();
        self.locals.deinit(self.gpa);
        self.loops.deinit(self.gpa);
    }

    inline fn ast(self: *const FnLowerer) *const parser.Ast {
        return &self.ws.files.items(.ast)[self.file_id];
    }

    inline fn lexed(self: *const FnLowerer) *const lexer.LexResult {
        return &self.ws.files.items(.lexed)[self.file_id];
    }

    inline fn src(self: *const FnLowerer) []const u8 {
        return self.ws.files.items(.src)[self.file_id];
    }

    inline fn tokSlice(self: *const FnLowerer, tok: u32) []const u8 {
        return resolve.tokText(self.src(), self.lexed(), tok);
    }

    inline fn isTerminated(self: *const FnLowerer) bool {
        return self.b.blocks.items[self.b.current_block].terminated;
    }

    fn allocVarId(self: *FnLowerer) VarId {
        const id = self.next_var_id;
        self.next_var_id += 1;
        return id;
    }

    /// Emits a `stack_alloc` into block 0 (`alloca_blk`) so it strictly dominates every
    /// instruction in the function and never grows the stack inside loops.
    fn emitEntryAlloca(self: *FnLowerer, size_bytes: u32, alignment: u32) !ValueId {
        const saved = self.b.current_block;
        self.b.switchToBlock(self.alloca_blk);
        const slot = try self.b.stackAlloc(@max(size_bytes, 8), @max(alignment, 8));
        self.b.switchToBlock(saved);
        return slot;
    }

    fn lookupLocal(self: *const FnLowerer, name: SymId) ?LocalBinding {
        var i = self.locals.items.len;
        while (i > 0) {
            i -= 1;
            if (self.locals.items[i].name == name) return self.locals.items[i];
        }
        return null;
    }

    fn bindVal(self: *FnLowerer, name: SymId, val: Val, declared_ty: TypeId) !void {
        if (name == .empty) return;
        const eff_ty = if (declared_ty != typeck.TY_ERROR and declared_ty != typeck.TY_VOID) declared_ty else val.ty;
        switch (val.kind) {
            .slice => {
                const pv = self.allocVarId();
                const lv = self.allocVarId();
                try self.b.writeVar(pv, self.b.current_block, val.val);
                try self.b.writeVar(lv, self.b.current_block, val.len);
                try self.locals.append(self.gpa, .{
                    .name = name,
                    .kind = .slice_var,
                    .ty = eff_ty,
                    .slot_a = pv,
                    .slot_b = lv,
                });
            },
            .agg_ptr => {
                // Copy aggregate into a dedicated local stack slot so mutations don't alias temporaries.
                const layout = self.tctx.layoutOf(eff_ty);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                try self.emitCopyBytes(slot, val.val, layout.size);
                try self.locals.append(self.gpa, .{
                    .name = name,
                    .kind = .agg_slot,
                    .ty = eff_ty,
                    .slot_a = slot,
                });
            },
            .scalar => {
                const vid = self.allocVarId();
                try self.b.writeVar(vid, self.b.current_block, val.val);
                try self.locals.append(self.gpa, .{
                    .name = name,
                    .kind = .scalar_var,
                    .ty = eff_ty,
                    .slot_a = vid,
                });
            },
            .void_val => {
                const vid = self.allocVarId();
                const z = try self.b.constU64(0);
                try self.b.writeVar(vid, self.b.current_block, z);
                try self.locals.append(self.gpa, .{
                    .name = name,
                    .kind = .scalar_var,
                    .ty = eff_ty,
                    .slot_a = vid,
                });
            },
        }
    }

    fn emitCopyBytes(self: *FnLowerer, dst_ptr: ValueId, src_ptr: ValueId, size_bytes: u32) !void {
        var off: u32 = 0;
        while (off + 8 <= size_bytes) : (off += 8) {
            const w = try self.b.load64(src_ptr, off);
            try self.b.store64(dst_ptr, w, off);
        }
        while (off + 4 <= size_bytes) : (off += 4) {
            const w = try self.b.load32(src_ptr, off);
            try self.b.store32(dst_ptr, w, off);
        }
        while (off < size_bytes) : (off += 1) {
            const w = try self.b.load8(src_ptr, off);
            try self.b.store8(dst_ptr, w, off);
        }
    }

    fn emitLoadTyped(self: *FnLowerer, ptr: ValueId, offset: u32, ty: TypeId) !Val {
        if (self.tctx.isFatSlice(ty)) {
            const p = try self.b.load64(ptr, offset);
            const l = try self.b.load64(ptr, offset + 8);
            return .{ .kind = .slice, .ty = ty, .val = p, .len = l };
        }
        if (self.tctx.isAggregate(ty)) {
            const sub_ptr = if (offset == 0) ptr else blk: {
                const off_v = try self.b.constU64(offset);
                break :blk try self.b.gep(ptr, off_v, 1);
            };
            return .{ .kind = .agg_ptr, .ty = ty, .val = sub_ptr };
        }
        const layout = self.tctx.layoutOf(ty);
        const v = switch (layout.size) {
            0 => try self.b.constU64(0),
            1 => try self.b.load8(ptr, offset),
            2 => blk: {
                const b0 = try self.b.load8(ptr, offset);
                const b1 = try self.b.load8(ptr, offset + 1);
                const s8 = try self.b.constU64(8);
                break :blk try self.b.bitOr(b0, try self.b.shl(b1, s8));
            },
            4 => try self.b.load32(ptr, offset),
            else => try self.b.load64(ptr, offset),
        };
        return .{ .kind = .scalar, .ty = ty, .val = v };
    }

    fn emitStoreTyped(self: *FnLowerer, ptr: ValueId, offset: u32, ty: TypeId, val: Val) !void {
        if (val.kind == .slice) {
            try self.b.store64(ptr, val.val, offset);
            try self.b.store64(ptr, val.len, offset + 8);
            return;
        }
        if (val.kind == .agg_ptr) {
            const layout = self.tctx.layoutOf(ty);
            const dst = if (offset == 0) ptr else blk: {
                const off_v = try self.b.constU64(offset);
                break :blk try self.b.gep(ptr, off_v, 1);
            };
            try self.emitCopyBytes(dst, val.val, layout.size);
            return;
        }
        const v = try self.toScalar(val);
        const layout = self.tctx.layoutOf(ty);
        switch (layout.size) {
            0 => {},
            1 => try self.b.store8(ptr, v, offset),
            2 => {
                try self.b.store8(ptr, v, offset);
                const s8 = try self.b.constU64(8);
                try self.b.store8(ptr, try self.b.lsr(v, s8), offset + 1);
            },
            4 => try self.b.store32(ptr, v, offset),
            else => try self.b.store64(ptr, v, offset),
        }
    }

    fn toScalar(self: *FnLowerer, v: Val) !ValueId {
        return switch (v.kind) {
            .scalar, .agg_ptr, .slice => v.val,
            .void_val => self.b.constU64(0),
        };
    }

    fn emitTrap(self: *FnLowerer, exit_code: u64) !void {
        if (self.isTerminated()) return;
        if (self.opts.mode == .native) {
            const code_v = try self.b.constU64(exit_code);
            _ = try self.b.syscall(1, &.{code_v}); // Darwin SYS_exit
        }
        try self.emitReturnVal(.{ .kind = .void_val, .ty = typeck.TY_VOID });
    }

    fn emitBoundsCheck(self: *FnLowerer, cond_ok: ValueId) !void {
        const ok_blk = try self.b.createBlock();
        const oob_blk = try self.b.createBlock();
        try self.b.branch(cond_ok, ok_blk, oob_blk);

        self.b.switchToBlock(oob_blk);
        try self.b.sealBlock(oob_blk);
        try self.emitTrap(101);

        self.b.switchToBlock(ok_blk);
        try self.b.sealBlock(ok_blk);
    }

    fn emitReturnVal(self: *FnLowerer, val: Val) !void {
        if (self.isTerminated()) return;
        if (self.abi.has_sret) {
            try self.emitStoreTyped(self.sret_ptr, 0, self.abi.ret_ty, val);
            try self.b.ret(null);
        } else if (self.abi.ssa_ret_type == .void) {
            try self.b.ret(null);
        } else {
            const rv = try self.toScalar(val);
            try self.b.ret(rv);
        }
    }

    // =========================================================================
    // Block & Statement Lowering
    // =========================================================================

    fn lowerBlock(self: *FnLowerer, block_node: NodeIndex) anyerror!Val {
        const saved_locals = self.locals.items.len;
        defer self.locals.shrinkRetainingCapacity(saved_locals);

        const a = self.ast();
        const span_s = a.nodes.items(.lhs)[block_node];
        const span_e = a.nodes.items(.rhs)[block_node];
        const stmts = a.extra_data.items[span_s..span_e];

        var last_val: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
        for (stmts, 0..) |stmt, idx| {
            if (self.isTerminated()) break;
            const stag = a.nodes.items(.tag)[stmt];
            const is_last = (idx + 1 == stmts.len);
            switch (stag) {
                .stmt_let => {
                    const info = a.letInfo(stmt);
                    const decl_ty: TypeId = if (info.ty != parser.null_node)
                        try typeck.resolveTypeNode(self.gpa, self.ws, self.res, self.tctx, self.file_id, info.ty, self.self_ty)
                    else
                        typeck.TY_ERROR;
                    const init_val: Val = if (info.init_expr != parser.null_node)
                        try self.lowerExprWithHint(info.init_expr, decl_ty)
                    else blk: {
                        const ty = if (decl_ty != typeck.TY_ERROR) decl_ty else typeck.TY_U64;
                        if (self.tctx.isAggregate(ty)) {
                            const l = self.tctx.layoutOf(ty);
                            const slot = try self.emitEntryAlloca(l.size, l.@"align");
                            break :blk Val{ .kind = .agg_ptr, .ty = ty, .val = slot };
                        }
                        break :blk Val{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(0) };
                    };
                    if (!self.isTerminated()) {
                        const name = try typeck.extractPatNameSym(self.gpa, self.ws, self.file_id, info.pat);
                        try self.bindVal(name, init_val, decl_ty);
                    }
                    last_val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
                },
                .stmt_expr_semi => {
                    const expr = a.nodes.items(.lhs)[stmt];
                    _ = try self.lowerExpr(expr);
                    last_val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
                },
                .stmt_expr => {
                    const expr = a.nodes.items(.lhs)[stmt];
                    const v = try self.lowerExpr(expr);
                    if (is_last) last_val = v;
                },
                .stmt_item, .inner_attr => {
                    last_val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
                },
                else => {},
            }
        }
        return last_val;
    }

    // =========================================================================
    // Expression Lowering
    // =========================================================================

    fn lowerExpr(self: *FnLowerer, node: NodeIndex) anyerror!Val {
        return self.lowerExprWithHint(node, typeck.TY_ERROR);
    }

    fn lowerExprWithHint(self: *FnLowerer, node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        if (node == parser.null_node or self.isTerminated()) {
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        const a = self.ast();
        const tag = a.nodes.items(.tag)[node];
        const main_tok = a.nodes.items(.main_tok)[node];
        const lhs = a.nodes.items(.lhs)[node];
        const rhs = a.nodes.items(.rhs)[node];

        switch (tag) {
            .expr_block => return self.lowerBlock(node),
            .expr_unsafe_block, .expr_const_block, .expr_try_block => return self.lowerBlock(lhs),
            .expr_paren => return self.lowerExprWithHint(lhs, hint_ty),
            .expr_literal => return self.lowerLiteral(main_tok, hint_ty),
            .expr_path => return self.lowerPathExpr(lhs, rhs, hint_ty),
            .expr_unary => return self.lowerUnary(main_tok, lhs, rhs),
            .expr_binary => return self.lowerBinary(main_tok, lhs, rhs),
            .expr_assign => return self.lowerAssign(main_tok, lhs, rhs),
            .expr_cast => return self.lowerCast(lhs, rhs),
            .expr_call => return self.lowerCall(node, lhs, hint_ty),
            .expr_method_call => return self.lowerMethodCall(node, main_tok, lhs),
            .expr_field => return self.lowerFieldExpr(main_tok, lhs),
            .expr_index => return self.lowerIndexExpr(lhs, rhs),
            .expr_struct_lit => return self.lowerStructLit(main_tok, lhs, rhs),
            .expr_array => return self.lowerArrayLit(lhs, rhs, hint_ty),
            .expr_array_repeat => return self.lowerArrayRepeat(lhs, rhs, hint_ty),
            .expr_tuple => {
                if (lhs == rhs) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                return self.lowerExpr(a.extra_data.items[lhs]);
            },
            .expr_if => return self.lowerIfExpr(lhs, rhs, hint_ty),
            .expr_match => return self.lowerMatchExpr(lhs, rhs, hint_ty),
            .expr_while => return self.lowerWhileExpr(lhs, rhs),
            .expr_for => return self.lowerForExpr(lhs, rhs),
            .expr_loop => return self.lowerLoopExpr(lhs, hint_ty),
            .expr_return => {
                const rv: Val = if (lhs != parser.null_node)
                    try self.lowerExprWithHint(lhs, self.abi.ret_ty)
                else
                    .{ .kind = .void_val, .ty = typeck.TY_VOID };
                try self.emitReturnVal(rv);
                return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
            },
            .expr_break => {
                if (self.loops.items.len > 0) {
                    const loop_idx = self.loops.items.len - 1;
                    if (lhs != parser.null_node) {
                        const bv = try self.lowerExpr(lhs);
                        const lctx = &self.loops.items[loop_idx];
                        if (lctx.break_var) |bvar| {
                            try self.b.writeVar(bvar, self.b.current_block, try self.toScalar(bv));
                            lctx.break_ty = bv.ty;
                            lctx.has_break_val = true;
                        }
                    }
                    const break_blk = self.loops.items[loop_idx].break_blk;
                    if (!self.isTerminated()) try self.b.jump(break_blk);
                }
                return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
            },
            .expr_continue => {
                if (self.loops.items.len > 0) {
                    const lctx = self.loops.items[self.loops.items.len - 1];
                    if (!self.isTerminated()) try self.b.jump(lctx.continue_blk);
                }
                return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
            },
            .expr_macro_call => return self.lowerMacroExpr(main_tok, lhs, rhs),
            else => return .{ .kind = .void_val, .ty = typeck.TY_VOID },
        }
    }

    fn lowerLiteral(self: *FnLowerer, tok: u32, hint_ty: TypeId) !Val {
        const ttag = self.lexed().tokens.items(.tag)[tok];
        const text = self.tokSlice(tok);
        switch (ttag) {
            .kw_true => return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(1) },
            .kw_false => return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(0) },
            .int_lit => {
                const v = typeck.parseRustInt(text) orelse return error.InvalidLiteral;
                const ty = inferIntLitType(text, hint_ty);
                return .{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(v) };
            },
            .byte_lit => {
                const bval = parseByteOrCharLit(text);
                return .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try self.b.constU64(bval) };
            },
            .char_lit => {
                const cval = parseByteOrCharLit(text);
                return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(cval) };
            },
            .str_lit, .raw_str_lit, .byte_str_lit, .raw_byte_str_lit => {
                const bytes = try unescapeStringLit(self.gpa, text, ttag);
                defer self.gpa.free(bytes);
                const off = try self.out.module.addRodata(self.gpa, bytes);
                const ptr = try self.b.strPtr(off, @intCast(bytes.len));
                const len_v = try self.b.constU64(bytes.len);
                const ty: TypeId = if (ttag == .byte_str_lit or ttag == .raw_byte_str_lit)
                    typeck.TY_SLICE_U8
                else
                    try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
                return .{ .kind = .slice, .ty = ty, .val = ptr, .len = len_v };
            },
            else => return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.constU64(0) },
        }
    }

    fn lowerPathExpr(self: *FnLowerer, start_tok: u32, end_tok: u32, hint_ty: TypeId) !Val {
        const segs = self.collectPathSegments(start_tok, end_tok);
        if (segs.len == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };

        const last_str = self.tokSlice(segs.toks[segs.len - 1]);

        // Single-segment local variable or Option::None.
        if (segs.len == 1) {
            if (std.mem.eql(u8, last_str, "None")) {
                return self.emitOptionNone(hint_ty);
            }
            const sym = try self.ws.interner.intern(self.gpa, last_str);
            if (self.lookupLocal(sym)) |loc| {
                return switch (loc.kind) {
                    .scalar_var => .{
                        .kind = .scalar,
                        .ty = loc.ty,
                        .val = try self.b.readVar(loc.slot_a, self.b.current_block),
                    },
                    .agg_slot => .{
                        .kind = .agg_ptr,
                        .ty = loc.ty,
                        .val = loc.slot_a,
                    },
                    .slice_var => .{
                        .kind = .slice,
                        .ty = loc.ty,
                        .val = try self.b.readVar(loc.slot_a, self.b.current_block),
                        .len = try self.b.readVar(loc.slot_b, self.b.current_block),
                    },
                };
            }
            // Top-level const item evaluation.
            if (self.res.lookupConst(sym)) |c_item| {
                return self.lowerConstItem(c_item);
            }
        }

        // Qualified associated constants & enum variants: `u64::MAX`, `Option::None`, etc.
        if (segs.len >= 2) {
            const prev_str = self.tokSlice(segs.toks[segs.len - 2]);
            if (std.mem.eql(u8, prev_str, "Option") and std.mem.eql(u8, last_str, "None")) {
                return self.emitOptionNone(hint_ty);
            }
            if (std.mem.eql(u8, last_str, "MAX")) {
                if (std.mem.eql(u8, prev_str, "u8")) return .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try self.b.constU64(std.math.maxInt(u8)) };
                if (std.mem.eql(u8, prev_str, "u16")) return .{ .kind = .scalar, .ty = typeck.TY_U16, .val = try self.b.constU64(std.math.maxInt(u16)) };
                if (std.mem.eql(u8, prev_str, "u32")) return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(std.math.maxInt(u32)) };
                if (std.mem.eql(u8, prev_str, "u64") or std.mem.eql(u8, prev_str, "usize")) {
                    return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.constU64(std.math.maxInt(u64)) };
                }
                if (std.mem.eql(u8, prev_str, "i32")) return .{ .kind = .scalar, .ty = typeck.TY_I32, .val = try self.b.constU64(@intCast(std.math.maxInt(i32))) };
                if (std.mem.eql(u8, prev_str, "i64") or std.mem.eql(u8, prev_str, "isize")) {
                    return .{ .kind = .scalar, .ty = typeck.TY_I64, .val = try self.b.constU64(@intCast(std.math.maxInt(i64))) };
                }
            }
            if (std.mem.eql(u8, last_str, "MIN")) {
                if (std.mem.eql(u8, prev_str, "u8") or std.mem.eql(u8, prev_str, "u16") or std.mem.eql(u8, prev_str, "u32") or std.mem.eql(u8, prev_str, "u64") or std.mem.eql(u8, prev_str, "usize")) {
                    return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.constU64(0) };
                }
            }
        }

        return error.UnknownVariable;
    }

    fn lowerConstItem(self: *FnLowerer, item_id: ItemId) anyerror!Val {
        const fi = self.res.items.items(.file_id)[item_id];
        const node = self.res.items.items(.ast_node)[item_id];
        const ast_c = &self.ws.files.items(.ast)[fi];
        const init_expr = ast_c.nodes.items(.rhs)[node];
        if (fi == self.file_id and init_expr != parser.null_node) {
            return self.lowerExpr(init_expr);
        }
        return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.constU64(0) };
    }

    fn emitOptionNone(self: *FnLowerer, hint_ty: TypeId) !Val {
        const opt_ty = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
            hint_ty
        else
            try self.tctx.internOption(self.gpa, typeck.TY_USIZE);
        const layout = self.tctx.layoutOf(opt_ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        const z = try self.b.constU64(0);
        try self.b.store64(slot, z, 0); // tag = 0 (None)
        try self.b.store64(slot, z, 8);
        return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
    }

    fn emitOptionSome(self: *FnLowerer, inner_val: Val, hint_ty: TypeId) !Val {
        const inner_ty = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
            self.tctx.types.items(.a)[hint_ty]
        else
            inner_val.ty;
        const opt_ty = try self.tctx.internOption(self.gpa, inner_ty);
        const layout = self.tctx.layoutOf(opt_ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        const one = try self.b.constU64(1);
        try self.b.store64(slot, one, 0); // tag = 1 (Some)
        try self.emitStoreTyped(slot, 8, inner_ty, inner_val);
        return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
    }

    fn lowerUnary(self: *FnLowerer, op_tok: u32, rhs_node: NodeIndex, is_mut_flag: u32) anyerror!Val {
        const op_tag = self.lexed().tokens.items(.tag)[op_tok];
        switch (op_tag) {
            .minus => {
                const v = try self.lowerExpr(rhs_node);
                const z = try self.b.constU64(0);
                return .{ .kind = .scalar, .ty = v.ty, .val = try self.b.sub(z, try self.toScalar(v)) };
            },
            .bang => {
                const v = try self.lowerExpr(rhs_node);
                const s = try self.toScalar(v);
                if (v.ty == typeck.TY_BOOL) {
                    const z = try self.b.constU64(0);
                    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, s, z) };
                }
                const all_ones = try self.b.constU64(std.math.maxInt(u64));
                return .{ .kind = .scalar, .ty = v.ty, .val = try self.b.bitXor(s, all_ones) };
            },
            .amp, .amp_amp => {
                const is_mut = is_mut_flag == 1;
                // Check if taking reference of an array/slice/local/field (`&x`, `&mut x`, `&arr`, `&s[a..b]`).
                const rtag = self.ast().nodes.items(.tag)[rhs_node];
                if (rtag == .expr_index) {
                    const idx_node = self.ast().nodes.items(.rhs)[rhs_node];
                    if (self.ast().nodes.items(.tag)[idx_node] == .expr_range) {
                        return self.lowerSliceRange(self.ast().nodes.items(.lhs)[rhs_node], idx_node);
                    }
                }
                if (try self.tryLowerLvalueAddr(rhs_node)) |lv| {
                    // `&[T; N]` coerces seamlessly when used as slice or `&[T; N]`.
                    if (lv.ty < self.tctx.types.len and self.tctx.types.items(.tag)[lv.ty] == .array) {
                        const elem_ty = self.tctx.types.items(.a)[lv.ty];
                        const arr_len = self.tctx.types.items(.b)[lv.ty];
                        const sl_ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem_ty), is_mut);
                        return .{ .kind = .slice, .ty = sl_ty, .val = lv.ptr, .len = try self.b.constU64(arr_len) };
                    }
                    const ref_ty = try self.tctx.internRef(self.gpa, lv.ty, is_mut);
                    return .{ .kind = .scalar, .ty = ref_ty, .val = lv.ptr };
                }
                const v = try self.lowerExpr(rhs_node);
                if (v.kind == .slice) return v;
                if (v.kind == .agg_ptr) {
                    const ref_ty = try self.tctx.internRef(self.gpa, v.ty, is_mut);
                    return .{ .kind = .scalar, .ty = ref_ty, .val = v.val };
                }
                const l = self.tctx.layoutOf(v.ty);
                const slot = try self.emitEntryAlloca(l.size, l.@"align");
                try self.emitStoreTyped(slot, 0, v.ty, v);
                const ref_ty = try self.tctx.internRef(self.gpa, v.ty, is_mut);
                return .{ .kind = .scalar, .ty = ref_ty, .val = slot };
            },
            .star => {
                const v = try self.lowerExpr(rhs_node);
                const inner_ty = self.tctx.derefType(v.ty);
                return self.emitLoadTyped(try self.toScalar(v), 0, inner_ty);
            },
            else => return self.lowerExpr(rhs_node),
        }
    }

    fn lowerSliceRange(self: *FnLowerer, base_node: NodeIndex, range_node: NodeIndex) anyerror!Val {
        const base = try self.lowerExpr(base_node);
        const r_lhs = self.ast().nodes.items(.lhs)[range_node];
        const r_rhs = self.ast().nodes.items(.rhs)[range_node];
        const r_tok = self.ast().nodes.items(.main_tok)[range_node];
        const inclusive = self.lexed().tokens.items(.tag)[r_tok] == .dot_dot_eq;

        var base_ptr: ValueId = base.val;
        var base_len: ValueId = base.len;
        var elem_ty: TypeId = typeck.TY_U8;

        if (base.kind == .slice) {
            elem_ty = self.tctx.sliceElemType(base.ty) orelse typeck.TY_U8;
        } else if (base.ty < self.tctx.types.len and self.tctx.types.items(.tag)[base.ty] == .array) {
            elem_ty = self.tctx.types.items(.a)[base.ty];
            base_len = try self.b.constU64(self.tctx.types.items(.b)[base.ty]);
        }

        const start_v: ValueId = if (r_lhs != parser.null_node) try self.toScalar(try self.lowerExpr(r_lhs)) else try self.b.constU64(0);
        var end_v: ValueId = if (r_rhs != parser.null_node) try self.toScalar(try self.lowerExpr(r_rhs)) else base_len;
        if (inclusive) {
            // Check end_v < base_len BEFORE adding 1 so u64::MAX cannot wrap.
            const inc_ok = try self.b.cmp(.cmp_ult, end_v, base_len);
            try self.emitBoundsCheck(inc_ok);
            const one = try self.b.constU64(1);
            end_v = try self.b.add(end_v, one);
        }
        // Bounds check: start <= end && end <= base_len (prevents reversed-range length underflow & OOB).
        const start_le_end = try self.b.cmp(.cmp_ule, start_v, end_v);
        const end_le_len = try self.b.cmp(.cmp_ule, end_v, base_len);
        const range_ok = try self.b.bitAnd(start_le_end, end_le_len);
        try self.emitBoundsCheck(range_ok);

        const elem_sz = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
        base_ptr = try self.b.gep(base_ptr, start_v, elem_sz);
        const new_len = try self.b.sub(end_v, start_v);
        const sl_ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem_ty), false);
        return .{ .kind = .slice, .ty = sl_ty, .val = base_ptr, .len = new_len };
    }

    fn lowerBinary(self: *FnLowerer, op_tok: u32, lhs_node: NodeIndex, rhs_node: NodeIndex) anyerror!Val {
        const op_tag = self.lexed().tokens.items(.tag)[op_tok];

        // Short-circuit `&&` and `||` with proper CFG branching.
        if (op_tag == .amp_amp or op_tag == .pipe_pipe) {
            const lv = try self.lowerExpr(lhs_node);
            const lc = try self.toScalar(lv);
            const rhs_blk = try self.b.createBlock();
            const merge_blk = try self.b.createBlock();
            const res_var = self.allocVarId();

            const short_val = try self.b.constU64(if (op_tag == .pipe_pipe) 1 else 0);
            try self.b.writeVar(res_var, self.b.current_block, short_val);
            if (op_tag == .amp_amp) {
                try self.b.branch(lc, rhs_blk, merge_blk);
            } else {
                try self.b.branch(lc, merge_blk, rhs_blk);
            }

            self.b.switchToBlock(rhs_blk);
            try self.b.sealBlock(rhs_blk);
            const rv = try self.lowerExpr(rhs_node);
            if (!self.isTerminated()) {
                try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(rv));
                try self.b.jump(merge_blk);
            }

            self.b.switchToBlock(merge_blk);
            try self.b.sealBlock(merge_blk);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.readVar(res_var, merge_blk) };
        }

        const lv = try self.lowerExpr(lhs_node);
        const rv = try self.lowerExprWithHint(rhs_node, lv.ty);
        const a_val = try self.toScalar(lv);
        const b_val = try self.toScalar(rv);
        const res_ty = if (lv.ty != typeck.TY_ERROR) lv.ty else rv.ty;
        const signed = self.tctx.isSigned(res_ty);

        return switch (op_tag) {
            .plus => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.add(a_val, b_val) },
            .minus => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.sub(a_val, b_val) },
            .star => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.mul(a_val, b_val) },
            .slash => .{ .kind = .scalar, .ty = res_ty, .val = if (signed) try self.b.sdiv(a_val, b_val) else try self.b.udiv(a_val, b_val) },
            .percent => .{
                .kind = .scalar,
                .ty = res_ty,
                .val = if (signed) blk: {
                    const q = try self.b.sdiv(a_val, b_val);
                    const prod = try self.b.mul(q, b_val);
                    break :blk try self.b.sub(a_val, prod);
                } else try self.b.urem(a_val, b_val),
            },
            .amp => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.bitAnd(a_val, b_val) },
            .pipe => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.bitOr(a_val, b_val) },
            .caret => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.bitXor(a_val, b_val) },
            .shl => .{ .kind = .scalar, .ty = res_ty, .val = try self.b.shl(a_val, b_val) },
            .shr => .{ .kind = .scalar, .ty = res_ty, .val = if (signed) try self.b.asr(a_val, b_val) else try self.b.lsr(a_val, b_val) },
            .eq_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, a_val, b_val) },
            .bang_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_ne, a_val, b_val) },
            .lt => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_lt else .cmp_ult, a_val, b_val) },
            .lt_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, a_val, b_val) },
            .gt => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_lt else .cmp_ult, b_val, a_val) },
            .gt_eq => .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, b_val, a_val) },
            else => .{ .kind = .scalar, .ty = res_ty, .val = a_val },
        };
    }

    const LvalueAddr = struct {
        ptr: ValueId,
        ty: TypeId,
    };

    fn tryLowerLvalueAddr(self: *FnLowerer, node: NodeIndex) anyerror!?LvalueAddr {
        const a = self.ast();
        const tag = a.nodes.items(.tag)[node];
        const main_tok = a.nodes.items(.main_tok)[node];
        const lhs = a.nodes.items(.lhs)[node];
        const rhs = a.nodes.items(.rhs)[node];

        switch (tag) {
            .expr_paren => return self.tryLowerLvalueAddr(lhs),
            .expr_path => {
                const segs = self.collectPathSegments(lhs, rhs);
                if (segs.len != 1) return null;
                const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[0]));
                const loc = self.lookupLocal(sym) orelse return null;
                if (loc.kind == .agg_slot) {
                    return .{ .ptr = loc.slot_a, .ty = loc.ty };
                }
                if (loc.kind == .scalar_var and isPtrType(self.tctx, loc.ty)) {
                    // Taking lvalue of `&mut Struct` (e.g. `self` inside a method).
                    return .{
                        .ptr = try self.b.readVar(loc.slot_a, self.b.current_block),
                        .ty = self.tctx.derefType(loc.ty),
                    };
                }
                return null;
            },
            .expr_unary => {
                if (self.lexed().tokens.items(.tag)[main_tok] == .star) {
                    const pv = try self.lowerExpr(lhs);
                    return .{ .ptr = try self.toScalar(pv), .ty = self.tctx.derefType(pv.ty) };
                }
                return null;
            },
            .expr_field => {
                const base_lv = (try self.tryLowerLvalueAddr(lhs)) orelse blk: {
                    const bv = try self.lowerExpr(lhs);
                    break :blk LvalueAddr{ .ptr = try self.toScalar(bv), .ty = self.tctx.derefType(bv.ty) };
                };
                return self.applyFieldOffset(base_lv, main_tok);
            },
            .expr_index => {
                const idx_v = try self.toScalar(try self.lowerExpr(rhs));
                // Base can be an array lvalue OR a slice!
                if (try self.tryLowerLvalueAddr(lhs)) |base_lv| {
                    const base_ty = self.tctx.derefType(base_lv.ty);
                    if (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .array) {
                        const elem_ty = self.tctx.types.items(.a)[base_ty];
                        const arr_len = try self.b.constU64(self.tctx.types.items(.b)[base_ty]);
                        try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, idx_v, arr_len));
                        const elem_sz = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
                        const elem_ptr = try self.b.gep(base_lv.ptr, idx_v, elem_sz);
                        return .{ .ptr = elem_ptr, .ty = elem_ty };
                    }
                }
                const bv = try self.lowerExpr(lhs);
                if (bv.kind == .slice) {
                    try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, idx_v, bv.len));
                }
                const elem_ty = self.tctx.sliceElemType(bv.ty) orelse typeck.TY_U8;
                const elem_sz = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
                const elem_ptr = try self.b.gep(bv.val, idx_v, elem_sz);
                return .{ .ptr = elem_ptr, .ty = elem_ty };
            },
            else => return null,
        }
    }

    fn applyFieldOffset(self: *FnLowerer, base_in: LvalueAddr, field_tok: u32) !?LvalueAddr {
        const ftag = self.lexed().tokens.items(.tag)[field_tok];
        const ftxt = self.tokSlice(field_tok);
        var cur = base_in;
        if (ftag == .int_lit or ftag == .float_lit) {
            // Handle both `.0` and chained `.0.0` (lexed as float literal `"0.0"`).
            var it = std.mem.splitScalar(u8, ftxt, '.');
            while (it.next()) |part| {
                const idx: u32 = @intCast(typeck.parseRustInt(part) orelse return null);
                const floc = self.tctx.lookupStructFieldByIndex(cur.ty, idx) orelse return null;
                if (floc.offset != 0) {
                    const off_v = try self.b.constU64(floc.offset);
                    cur.ptr = try self.b.gep(cur.ptr, off_v, 1);
                }
                cur.ty = floc.ty;
            }
            return cur;
        }
        const fsym = try self.ws.interner.intern(self.gpa, ftxt);
        const floc = self.tctx.lookupStructField(cur.ty, fsym) orelse return null;
        if (floc.offset != 0) {
            const off_v = try self.b.constU64(floc.offset);
            cur.ptr = try self.b.gep(cur.ptr, off_v, 1);
        }
        cur.ty = floc.ty;
        return cur;
    }

    fn lowerAssign(self: *FnLowerer, op_tok: u32, lhs_node: NodeIndex, rhs_node: NodeIndex) anyerror!Val {
        const op_tag = self.lexed().tokens.items(.tag)[op_tok];
        const a = self.ast();
        const ltag = a.nodes.items(.tag)[lhs_node];

        // Case 1: Local scalar / slice / agg variable assignment (`x = ...`, `x += ...`).
        if (ltag == .expr_path) {
            const segs = self.collectPathSegments(a.nodes.items(.lhs)[lhs_node], a.nodes.items(.rhs)[lhs_node]);
            if (segs.len == 1) {
                const sym = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[0]));
                if (self.lookupLocal(sym)) |loc| {
                    const rv = try self.lowerExprWithHint(rhs_node, loc.ty);
                    switch (loc.kind) {
                        .scalar_var => {
                            const new_val = if (op_tag == .eq)
                                try self.toScalar(rv)
                            else blk: {
                                const old_v = try self.b.readVar(loc.slot_a, self.b.current_block);
                                break :blk try self.applyCompoundOp(op_tag, loc.ty, old_v, try self.toScalar(rv));
                            };
                            try self.b.writeVar(loc.slot_a, self.b.current_block, new_val);
                            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                        },
                        .slice_var => {
                            try self.b.writeVar(loc.slot_a, self.b.current_block, rv.val);
                            try self.b.writeVar(loc.slot_b, self.b.current_block, rv.len);
                            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                        },
                        .agg_slot => {
                            try self.emitStoreTyped(loc.slot_a, 0, loc.ty, rv);
                            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                        },
                    }
                }
            }
        }

        // Case 2: Memory lvalue (`self.start = ...`, `self.0[i] |= ...`, `arr[i] = ...`, `*p = ...`).
        if (try self.tryLowerLvalueAddr(lhs_node)) |lv| {
            const rv = try self.lowerExprWithHint(rhs_node, lv.ty);
            if (op_tag == .eq) {
                try self.emitStoreTyped(lv.ptr, 0, lv.ty, rv);
            } else {
                const old_val = try self.emitLoadTyped(lv.ptr, 0, lv.ty);
                const updated = try self.applyCompoundOp(op_tag, lv.ty, try self.toScalar(old_val), try self.toScalar(rv));
                try self.emitStoreTyped(lv.ptr, 0, lv.ty, .{ .kind = .scalar, .ty = lv.ty, .val = updated });
            }
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }

        return error.UnsupportedConstruct;
    }

    fn applyCompoundOp(self: *FnLowerer, op_tag: lexer.TokenTag, ty: TypeId, old_v: ValueId, rhs_v: ValueId) !ValueId {
        const signed = self.tctx.isSigned(ty);
        return switch (op_tag) {
            .plus_eq => self.b.add(old_v, rhs_v),
            .minus_eq => self.b.sub(old_v, rhs_v),
            .star_eq => self.b.mul(old_v, rhs_v),
            .slash_eq => if (signed) self.b.sdiv(old_v, rhs_v) else self.b.udiv(old_v, rhs_v),
            .percent_eq => if (signed) blk: {
                const q = try self.b.sdiv(old_v, rhs_v);
                const prod = try self.b.mul(q, rhs_v);
                break :blk try self.b.sub(old_v, prod);
            } else try self.b.urem(old_v, rhs_v),
            .amp_eq => self.b.bitAnd(old_v, rhs_v),
            .pipe_eq => self.b.bitOr(old_v, rhs_v),
            .caret_eq => self.b.bitXor(old_v, rhs_v),
            .shl_eq => self.b.shl(old_v, rhs_v),
            .shr_eq => if (signed) self.b.asr(old_v, rhs_v) else self.b.lsr(old_v, rhs_v),
            else => rhs_v,
        };
    }

    fn lowerCast(self: *FnLowerer, expr_node: NodeIndex, ty_node: NodeIndex) anyerror!Val {
        const target_ty = try typeck.resolveTypeNode(self.gpa, self.ws, self.res, self.tctx, self.file_id, ty_node, self.self_ty);
        const v = try self.lowerExprWithHint(expr_node, target_ty);
        var s = try self.toScalar(v);
        switch (target_ty) {
            typeck.TY_U8 => {
                const mask = try self.b.constU64(0xFF);
                s = try self.b.bitAnd(s, mask);
            },
            typeck.TY_U16 => {
                const mask = try self.b.constU64(0xFFFF);
                s = try self.b.bitAnd(s, mask);
            },
            typeck.TY_U32 => {
                const mask = try self.b.constU64(0xFFFF_FFFF);
                s = try self.b.bitAnd(s, mask);
            },
            typeck.TY_I8 => {
                const sh = try self.b.constU64(56);
                s = try self.b.asr(try self.b.shl(s, sh), sh);
            },
            typeck.TY_I16 => {
                const sh = try self.b.constU64(48);
                s = try self.b.asr(try self.b.shl(s, sh), sh);
            },
            typeck.TY_I32 => {
                const sh = try self.b.constU64(32);
                s = try self.b.asr(try self.b.shl(s, sh), sh);
            },
            typeck.TY_BOOL => {
                const z = try self.b.constU64(0);
                s = try self.b.cmp(.cmp_ne, s, z);
            },
            else => {},
        }
        return .{ .kind = .scalar, .ty = target_ty, .val = s };
    }

    fn lowerFieldExpr(self: *FnLowerer, field_tok: u32, recv_node: NodeIndex) anyerror!Val {
        const base_lv: LvalueAddr = (try self.tryLowerLvalueAddr(recv_node)) orelse blk: {
            const rv = try self.lowerExpr(recv_node);
            break :blk LvalueAddr{ .ptr = try self.toScalar(rv), .ty = self.tctx.derefType(rv.ty) };
        };
        const target = (try self.applyFieldOffset(base_lv, field_tok)) orelse return error.UnsupportedConstruct;
        return self.emitLoadTyped(target.ptr, 0, target.ty);
    }

    fn lowerIndexExpr(self: *FnLowerer, base_node: NodeIndex, idx_node: NodeIndex) anyerror!Val {
        const idx_v = try self.toScalar(try self.lowerExpr(idx_node));
        if (try self.tryLowerLvalueAddr(base_node)) |base_lv| {
            const base_ty = self.tctx.derefType(base_lv.ty);
            if (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .array) {
                const elem_ty = self.tctx.types.items(.a)[base_ty];
                const arr_len = try self.b.constU64(self.tctx.types.items(.b)[base_ty]);
                try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, idx_v, arr_len));
                const elem_sz = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
                const ptr = try self.b.gep(base_lv.ptr, idx_v, elem_sz);
                return self.emitLoadTyped(ptr, 0, elem_ty);
            }
        }
        const bv = try self.lowerExpr(base_node);
        if (bv.kind == .slice) {
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, idx_v, bv.len));
        }
        const elem_ty = self.tctx.sliceElemType(bv.ty) orelse typeck.TY_U8;
        const elem_sz = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
        const ptr = try self.b.gep(bv.val, idx_v, elem_sz);
        return self.emitLoadTyped(ptr, 0, elem_ty);
    }

    fn lowerStructLit(self: *FnLowerer, path_tok: u32, span_s: u32, span_e: u32) anyerror!Val {
        // Resolve struct path starting at `path_tok` up to `.l_brace`.
        const tok_tags = self.lexed().tokens.items(.tag);
        var last_id = path_tok;
        var t = path_tok;
        while (t < tok_tags.len and tok_tags[t] != .l_brace and tok_tags[t] != .eof) : (t += 1) {
            if (tok_tags[t].isIdentLike() or tok_tags[t] == .kw_Self) last_id = t;
        }
        const name_str = self.tokSlice(last_id);
        const struct_ty: TypeId = if (std.mem.eql(u8, name_str, "Self"))
            self.self_ty
        else blk: {
            const sym = try self.ws.interner.intern(self.gpa, name_str);
            const item_id = self.res.lookupType(sym) orelse return error.UnsupportedConstruct;
            break :blk self.tctx.item_to_type.get(item_id) orelse return error.UnsupportedConstruct;
        };

        const layout = self.tctx.layoutOf(struct_ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");

        const a = self.ast();
        const field_nodes = a.extra_data.items[span_s..span_e];

        // If `..base` update syntax is present (non-`expr_struct_field` tail node), copy base first!
        for (field_nodes) |fnode| {
            if (a.nodes.items(.tag)[fnode] != .expr_struct_field) {
                const base_val = try self.lowerExpr(fnode);
                try self.emitStoreTyped(slot, 0, struct_ty, base_val);
            }
        }

        // Write each explicitly provided field into its exact computed byte offset.
        for (field_nodes) |fnode| {
            if (a.nodes.items(.tag)[fnode] != .expr_struct_field) continue;
            const ftok = a.nodes.items(.main_tok)[fnode];
            const val_expr = a.nodes.items(.rhs)[fnode];
            const fsym = try self.ws.interner.intern(self.gpa, self.tokSlice(ftok));
            const floc = self.tctx.lookupStructField(struct_ty, fsym) orelse continue;

            const fval: Val = if (val_expr != parser.null_node)
                try self.lowerExprWithHint(val_expr, floc.ty)
            else blk: {
                // Shorthand `Match { start, end }` -> lookup local variable with same name!
                const loc = self.lookupLocal(fsym) orelse return error.UnknownVariable;
                break :blk switch (loc.kind) {
                    .scalar_var => Val{ .kind = .scalar, .ty = loc.ty, .val = try self.b.readVar(loc.slot_a, self.b.current_block) },
                    .agg_slot => Val{ .kind = .agg_ptr, .ty = loc.ty, .val = loc.slot_a },
                    .slice_var => Val{
                        .kind = .slice,
                        .ty = loc.ty,
                        .val = try self.b.readVar(loc.slot_a, self.b.current_block),
                        .len = try self.b.readVar(loc.slot_b, self.b.current_block),
                    },
                };
            };
            try self.emitStoreTyped(slot, floc.offset, floc.ty, fval);
        }

        return .{ .kind = .agg_ptr, .ty = struct_ty, .val = slot };
    }

    fn lowerArrayLit(self: *FnLowerer, span_s: u32, span_e: u32, hint_ty: TypeId) anyerror!Val {
        const elems = self.ast().extra_data.items[span_s..span_e];
        var elem_ty: TypeId = typeck.TY_U64;
        var has_hint = false;
        if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .array) {
            elem_ty = self.tctx.types.items(.a)[hint_ty];
            has_hint = true;
        } else if (hint_ty == typeck.TY_SLICE_U8) {
            elem_ty = typeck.TY_U8;
            has_hint = true;
        }
        // Lower elements FIRST so we know the exact element type & layout before stack allocation!
        var lowered_vals: std.ArrayListUnmanaged(Val) = .empty;
        defer lowered_vals.deinit(self.gpa);
        try lowered_vals.ensureTotalCapacity(self.gpa, elems.len);
        for (elems, 0..) |en, i| {
            const v = try self.lowerExprWithHint(en, if (has_hint) elem_ty else typeck.TY_ERROR);
            if (i == 0 and !has_hint and v.ty != typeck.TY_ERROR) {
                elem_ty = v.ty;
                has_hint = true;
            }
            lowered_vals.appendAssumeCapacity(v);
        }
        const elem_l = self.tctx.layoutOf(elem_ty);
        const stride = @max(@as(u32, 1), (elem_l.size +| (@max(elem_l.@"align", 1) - 1)) & ~(@max(elem_l.@"align", 1) - 1));
        const total = stride *| @as(u32, @intCast(elems.len));
        const slot = try self.emitEntryAlloca(@max(total, 8), @max(elem_l.@"align", 8));
        for (lowered_vals.items, 0..) |v, i| {
            try self.emitStoreTyped(slot, @intCast(i * stride), elem_ty, v);
        }
        const arr_ty = try self.tctx.internArray(self.gpa, elem_ty, @intCast(elems.len));
        return .{ .kind = .agg_ptr, .ty = arr_ty, .val = slot };
    }

    fn lowerArrayRepeat(self: *FnLowerer, val_node: NodeIndex, count_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        var elem_ty: TypeId = typeck.TY_U64;
        if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .array) {
            elem_ty = self.tctx.types.items(.a)[hint_ty];
        }
        const cnt_txt = self.tokSlice(self.ast().nodes.items(.main_tok)[count_node]);
        const count: u32 = @intCast(typeck.parseRustInt(cnt_txt) orelse 0);
        const elem_val = try self.lowerExprWithHint(val_node, elem_ty);
        if (hint_ty == typeck.TY_ERROR and elem_val.ty != typeck.TY_ERROR) {
            elem_ty = elem_val.ty;
        }
        const elem_l = self.tctx.layoutOf(elem_ty);
        const stride = @max(@as(u32, 1), elem_l.size);
        const slot = try self.emitEntryAlloca(@max(stride * count, 8), @max(elem_l.@"align", 8));
        for (0..count) |i| {
            try self.emitStoreTyped(slot, @intCast(i * stride), elem_ty, elem_val);
        }
        const arr_ty = try self.tctx.internArray(self.gpa, elem_ty, count);
        return .{ .kind = .agg_ptr, .ty = arr_ty, .val = slot };
    }

    // =========================================================================
    // Calls, Methods, Intrinsics (`memchr`, `sfi_*`, `Option::Some`, Tuple Structs)
    // =========================================================================

    fn lowerCall(self: *FnLowerer, call_node: NodeIndex, callee_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        const a = self.ast();
        const args = a.callArgs(call_node);
        if (a.nodes.items(.tag)[callee_node] != .expr_path) return error.UnsupportedConstruct;

        const segs = self.collectPathSegments(a.nodes.items(.lhs)[callee_node], a.nodes.items(.rhs)[callee_node]);
        if (segs.len == 0) return error.UnknownFunction;

        const last_str = self.tokSlice(segs.toks[segs.len - 1]);

        // 1. Built-in `Option::Some(v)` / `Some(v)`
        if (std.mem.eql(u8, last_str, "Some") and args.len == 1) {
            const inner_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
                self.tctx.types.items(.a)[hint_ty]
            else
                typeck.TY_ERROR;
            const iv = try self.lowerExprWithHint(args[0], inner_hint);
            return self.emitOptionSome(iv, hint_ty);
        }

        // 2. Built-in `memchr::memchr(needle, haystack)` -> `Op.memchr` wrapped in `Option<usize>`!
        if (std.mem.eql(u8, last_str, "memchr") and args.len == 2) {
            const needle = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_U8));
            const hay = try self.lowerExpr(args[1]);
            const found_idx = try self.b.memchr(hay.val, needle, hay.len);
            const not_found = try self.b.constU64(std.math.maxInt(u64));
            const is_some = try self.b.cmp(.cmp_ne, found_idx, not_found);
            const opt_ty = try self.tctx.internOption(self.gpa, typeck.TY_USIZE);
            const slot = try self.emitEntryAlloca(16, 8);
            try self.b.store64(slot, is_some, 0);
            try self.b.store64(slot, found_idx, 8);
            return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
        }

        // 3. Built-in SFI 4 GiB `uxtw` memory intrinsics (`sfi_load8/store8/load64/store64`)
        if (std.mem.eql(u8, last_str, "sfi_load8") and args.len == 1) {
            const idx = try self.toScalar(try self.lowerExpr(args[0]));
            return .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try self.b.sfiLoad8(idx) };
        }
        if (std.mem.eql(u8, last_str, "sfi_store8") and args.len == 2) {
            const idx = try self.toScalar(try self.lowerExpr(args[0]));
            const val = try self.toScalar(try self.lowerExpr(args[1]));
            try self.b.sfiStore8(idx, val);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (std.mem.eql(u8, last_str, "sfi_load64") and args.len == 1) {
            const idx = try self.toScalar(try self.lowerExpr(args[0]));
            return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.sfiLoad64(idx) };
        }
        if (std.mem.eql(u8, last_str, "sfi_store64") and args.len == 2) {
            const idx = try self.toScalar(try self.lowerExpr(args[0]));
            const val = try self.toScalar(try self.lowerExpr(args[1]));
            try self.b.sfiStore64(idx, val);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (std.mem.eql(u8, last_str, "zblaze_syscall") and args.len >= 1) {
            const num_txt = self.tokSlice(self.ast().nodes.items(.main_tok)[args[0]]);
            const sys_num: u32 = @intCast(typeck.parseRustInt(num_txt) orelse 1);
            var sargs: [6]ValueId = undefined;
            const n_sargs = @min(args.len - 1, 6);
            for (0..n_sargs) |si| {
                sargs[si] = try self.toScalar(try self.lowerExpr(args[si + 1]));
            }
            const rv = try self.b.syscall(sys_num, sargs[0..n_sargs]);
            return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = rv };
        }

        // 4. Built-in `usize::from(x)` / `u64::from(x)` / `u32::from(x)`
        if (segs.len >= 2 and std.mem.eql(u8, last_str, "from") and args.len == 1) {
            const ty_name = self.tokSlice(segs.toks[segs.len - 2]);
            if (primitiveFromName(ty_name)) |pty| {
                const v = try self.lowerExpr(args[0]);
                return .{ .kind = .scalar, .ty = pty, .val = try self.toScalar(v) };
            }
        }

        // 5. Tuple struct constructor `ByteSet([0; 4])` / `BitSet([0; 4])`!
        if (segs.len == 1) {
            const sym = try self.ws.interner.intern(self.gpa, last_str);
            if (self.res.lookupType(sym)) |type_item| {
                if (self.tctx.item_to_type.get(type_item)) |sty| {
                    if (self.tctx.types.items(.tag)[sty] == .struct_ty) {
                        const layout = self.tctx.layoutOf(sty);
                        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                        for (args, 0..) |arg_node, idx| {
                            const floc = self.tctx.lookupStructFieldByIndex(sty, @intCast(idx)) orelse continue;
                            const av = try self.lowerExprWithHint(arg_node, floc.ty);
                            try self.emitStoreTyped(slot, floc.offset, floc.ty, av);
                        }
                        return .{ .kind = .agg_ptr, .ty = sty, .val = slot };
                    }
                }
            }
        }

        // 6. Associated function call `Type::method(args...)` / `Self::method(args...)`!
        if (segs.len >= 2) {
            const owner_str = self.tokSlice(segs.toks[segs.len - 2]);
            const owner_sym: SymId = if (std.mem.eql(u8, owner_str, "Self"))
                self.tctx.structNameSym(self.self_ty) orelse .empty
            else
                try self.ws.interner.intern(self.gpa, owner_str);
            const meth_sym = try self.ws.interner.intern(self.gpa, last_str);
            if (owner_sym != .empty) {
                if (self.res.lookupMethod(owner_sym, meth_sym)) |meth_item| {
                    if (self.out.fn_by_item.get(meth_item)) |callee_id| {
                        return self.emitDirectCall(callee_id, null, args);
                    }
                }
            }
        }

        // 7. Regular free function call `foo(args...)`!
        const fn_sym = try self.ws.interner.intern(self.gpa, last_str);
        if (self.out.fn_by_name.get(fn_sym)) |callee_id| {
            return self.emitDirectCall(callee_id, null, args);
        }

        return error.UnknownFunction;
    }

    fn lowerMethodCall(self: *FnLowerer, call_node: NodeIndex, name_tok: u32, recv_node: NodeIndex) anyerror!Val {
        const meth_name = self.tokSlice(name_tok);
        const args = self.ast().methodCallArgs(call_node);

        // Evaluate receiver carefully: if it's an lvalue aggregate, preserve its address so `&mut self` mutates in place!
        const recv_lv = try self.tryLowerLvalueAddr(recv_node);
        const recv: Val = if (recv_lv) |lv| blk: {
            if (self.tctx.isAggregate(lv.ty)) {
                break :blk Val{ .kind = .agg_ptr, .ty = lv.ty, .val = lv.ptr };
            }
            break :blk try self.lowerExpr(recv_node);
        } else try self.lowerExpr(recv_node);

        // Built-in slice / `&str` methods: `.len()`, `.is_empty()`, `.as_bytes()`.
        if (recv.kind == .slice) {
            if (std.mem.eql(u8, meth_name, "len")) {
                return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = recv.len };
            }
            if (std.mem.eql(u8, meth_name, "is_empty")) {
                const z = try self.b.constU64(0);
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, recv.len, z) };
            }
            if (std.mem.eql(u8, meth_name, "as_bytes")) {
                return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = recv.val, .len = recv.len };
            }
        }

        // Built-in array `.len()` / `.is_empty()`.
        const deref_ty = self.tctx.derefType(recv.ty);
        if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .array) {
            const arr_len = self.tctx.types.items(.b)[deref_ty];
            if (std.mem.eql(u8, meth_name, "len")) {
                return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(arr_len) };
            }
            if (std.mem.eql(u8, meth_name, "is_empty")) {
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(if (arr_len == 0) 1 else 0) };
            }
        }

        // Built-in `Option<T>` methods: `.is_some()`, `.is_none()`, `.unwrap()`, `.unwrap_or(d)`.
        if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .option_ty) {
            const inner_ty = self.tctx.types.items(.a)[deref_ty];
            const opt_ptr = try self.toScalar(recv);
            if (std.mem.eql(u8, meth_name, "is_some")) {
                const tag_v = try self.b.load64(opt_ptr, 0);
                const z = try self.b.constU64(0);
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_ne, tag_v, z) };
            }
            if (std.mem.eql(u8, meth_name, "is_none")) {
                const tag_v = try self.b.load64(opt_ptr, 0);
                const z = try self.b.constU64(0);
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, tag_v, z) };
            }
            if (std.mem.eql(u8, meth_name, "unwrap")) {
                return self.emitLoadTyped(opt_ptr, 8, inner_ty);
            }
            if (std.mem.eql(u8, meth_name, "unwrap_or") and args.len == 1) {
                const tag_v = try self.b.load64(opt_ptr, 0);
                const some_val = try self.emitLoadTyped(opt_ptr, 8, inner_ty);
                const def_val = try self.lowerExprWithHint(args[0], inner_ty);
                if (self.tctx.isAggregate(inner_ty)) {
                    const layout = self.tctx.layoutOf(inner_ty);
                    const out_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                    const some_blk = try self.b.createBlock();
                    const none_blk = try self.b.createBlock();
                    const merge_blk = try self.b.createBlock();
                    try self.b.branch(tag_v, some_blk, none_blk);

                    self.b.switchToBlock(some_blk);
                    try self.b.sealBlock(some_blk);
                    try self.emitStoreTyped(out_slot, 0, inner_ty, some_val);
                    try self.b.jump(merge_blk);

                    self.b.switchToBlock(none_blk);
                    try self.b.sealBlock(none_blk);
                    try self.emitStoreTyped(out_slot, 0, inner_ty, def_val);
                    try self.b.jump(merge_blk);

                    self.b.switchToBlock(merge_blk);
                    try self.b.sealBlock(merge_blk);
                    return .{ .kind = .agg_ptr, .ty = inner_ty, .val = out_slot };
                }
                const sel = try self.b.select(.u64, tag_v, try self.toScalar(some_val), try self.toScalar(def_val));
                return .{ .kind = .scalar, .ty = inner_ty, .val = sel };
            }
        }

        // User-defined method dispatch via `res.lookupMethod(owner_type, meth_sym)`!
        if (self.tctx.structNameSym(deref_ty)) |owner_sym| {
            const meth_sym = try self.ws.interner.intern(self.gpa, meth_name);
            if (self.res.lookupMethod(owner_sym, meth_sym)) |meth_item| {
                if (self.out.fn_by_item.get(meth_item)) |callee_id| {
                    return self.emitDirectCall(callee_id, recv, args);
                }
            }
        }

        return error.UnknownFunction;
    }

    fn emitDirectCall(self: *FnLowerer, callee_id: FnId, self_recv: ?Val, arg_nodes: []const NodeIndex) anyerror!Val {
        const callee_abi = self.out.fn_abis.items[callee_id];
        const callee_sig = self.tctx.fn_sigs.get(callee_abi.item_id).?;
        const sig_params = self.tctx.fnSigParams(callee_sig);

        var call_args: [8]ValueId = undefined;
        var n_args: usize = 0;

        var sret_slot: ValueId = NONE;
        if (callee_abi.has_sret) {
            const layout = self.tctx.layoutOf(callee_abi.ret_ty);
            sret_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            call_args[n_args] = sret_slot;
            n_args += 1;
        }

        var arg_idx: usize = 0;
        for (sig_params) |p| {
            if (p.ty == typeck.TY_VOID) {
                if (!p.is_self and arg_idx < arg_nodes.len) {
                    _ = try self.lowerExpr(arg_nodes[arg_idx]);
                    arg_idx += 1;
                }
                continue;
            }
            const v: Val = if (p.is_self) blk: {
                break :blk self_recv orelse return error.UnsupportedConstruct;
            } else blk: {
                if (arg_idx >= arg_nodes.len) return error.UnsupportedConstruct;
                const node = arg_nodes[arg_idx];
                arg_idx += 1;
                break :blk try self.lowerExprWithHint(node, p.ty);
            };

            if (self.tctx.isFatSlice(p.ty)) {
                if (n_args + 2 > 8) return error.TooManyParams;
                call_args[n_args] = v.val;
                call_args[n_args + 1] = v.len;
                n_args += 2;
            } else if (self.tctx.isAggregate(p.ty) and !p.self_is_ref) {
                // Pass aggregate by value via a fresh caller stack copy pointer.
                if (n_args + 1 > 8) return error.TooManyParams;
                const layout = self.tctx.layoutOf(p.ty);
                const copy_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                try self.emitStoreTyped(copy_slot, 0, p.ty, v);
                call_args[n_args] = copy_slot;
                n_args += 1;
            } else {
                if (n_args + 1 > 8) return error.TooManyParams;
                call_args[n_args] = try self.toScalar(v);
                n_args += 1;
            }
        }

        const ret_v = try self.b.call(callee_id, callee_abi.ssa_ret_type, call_args[0..n_args]);
        if (callee_abi.has_sret) {
            if (self.tctx.isFatSlice(callee_abi.ret_ty)) {
                return self.emitLoadTyped(sret_slot, 0, callee_abi.ret_ty);
            }
            return .{ .kind = .agg_ptr, .ty = callee_abi.ret_ty, .val = sret_slot };
        }
        if (callee_abi.ssa_ret_type == .void) {
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        return .{ .kind = .scalar, .ty = callee_abi.ret_ty, .val = ret_v };
    }

    // =========================================================================
    // Control Flow (`if` / `if let` / `match` / `while` / `for` / `loop`)
    // =========================================================================

    fn lowerIfExpr(self: *FnLowerer, span_s: u32, span_e: u32, hint_ty: TypeId) anyerror!Val {
        const elems = self.ast().extra_data.items[span_s..span_e];
        const cond_node = elems[0];
        const then_node = elems[1];
        const else_node = elems[2];

        const a = self.ast();
        const is_if_let = a.nodes.items(.tag)[cond_node] == .expr_let_cond;

        const then_blk = try self.b.createBlock();
        const else_blk = try self.b.createBlock();
        const merge_blk = try self.b.createBlock();

        var if_let_pat: NodeIndex = parser.null_node;
        var if_let_scrut: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };

        if (is_if_let) {
            if_let_pat = a.nodes.items(.lhs)[cond_node];
            const rhs_expr = a.nodes.items(.rhs)[cond_node];
            if_let_scrut = try self.lowerExpr(rhs_expr);
            const tag_v = try self.b.load64(try self.toScalar(if_let_scrut), 0);
            try self.b.branch(tag_v, then_blk, else_blk);
        } else {
            const cond_v = try self.lowerExpr(cond_node);
            try self.b.branch(try self.toScalar(cond_v), then_blk, else_blk);
        }

        const res_var = self.allocVarId();
        const res_len_var = self.allocVarId();
        var agg_slot: ValueId = NONE;
        var result_ty: TypeId = typeck.TY_VOID;
        var result_kind: ValKind = .void_val;
        var any_reaches_merge = false;

        if (hint_ty != typeck.TY_ERROR and self.tctx.isAggregate(hint_ty)) {
            const layout = self.tctx.layoutOf(hint_ty);
            agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            result_ty = hint_ty;
            result_kind = .agg_ptr;
        }

        // Then branch
        self.b.switchToBlock(then_blk);
        try self.b.sealBlock(then_blk);
        const saved_then_locals = self.locals.items.len;
        if (is_if_let) {
            try self.bindOptionSomePattern(if_let_pat, if_let_scrut);
        }
        const then_v = try self.lowerExprWithHint(then_node, hint_ty);
        self.locals.shrinkRetainingCapacity(saved_then_locals);
        if (!self.isTerminated()) {
            any_reaches_merge = true;
            if (then_v.kind == .agg_ptr) {
                if (agg_slot == NONE) {
                    const layout = self.tctx.layoutOf(then_v.ty);
                    agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                    result_ty = then_v.ty;
                    result_kind = .agg_ptr;
                }
                try self.emitStoreTyped(agg_slot, 0, result_ty, then_v);
            } else if (then_v.kind == .slice) {
                try self.b.writeVar(res_var, self.b.current_block, then_v.val);
                try self.b.writeVar(res_len_var, self.b.current_block, then_v.len);
                result_ty = then_v.ty;
                result_kind = .slice;
            } else if (then_v.kind == .scalar) {
                try self.b.writeVar(res_var, self.b.current_block, then_v.val);
                result_ty = then_v.ty;
                result_kind = .scalar;
            }
            try self.b.jump(merge_blk);
        }

        // Else branch
        self.b.switchToBlock(else_blk);
        try self.b.sealBlock(else_blk);
        if (else_node != parser.null_node) {
            const else_v = try self.lowerExprWithHint(else_node, if (result_ty != typeck.TY_VOID) result_ty else hint_ty);
            if (!self.isTerminated()) {
                any_reaches_merge = true;
                if (else_v.kind == .agg_ptr) {
                    if (agg_slot == NONE) {
                        const layout = self.tctx.layoutOf(else_v.ty);
                        agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                        result_ty = else_v.ty;
                        result_kind = .agg_ptr;
                    }
                    try self.emitStoreTyped(agg_slot, 0, result_ty, else_v);
                } else if (else_v.kind == .slice) {
                    try self.b.writeVar(res_var, self.b.current_block, else_v.val);
                    try self.b.writeVar(res_len_var, self.b.current_block, else_v.len);
                    if (result_kind == .void_val) {
                        result_ty = else_v.ty;
                        result_kind = .slice;
                    }
                } else if (else_v.kind == .scalar) {
                    try self.b.writeVar(res_var, self.b.current_block, else_v.val);
                    if (result_kind == .void_val) {
                        result_ty = else_v.ty;
                        result_kind = .scalar;
                    }
                }
                try self.b.jump(merge_blk);
            }
        } else {
            any_reaches_merge = true;
            if (result_kind == .scalar) {
                try self.b.writeVar(res_var, self.b.current_block, try self.b.constU64(0));
            } else if (result_kind == .slice) {
                const z = try self.b.constU64(0);
                try self.b.writeVar(res_var, self.b.current_block, z);
                try self.b.writeVar(res_len_var, self.b.current_block, z);
            }
            try self.b.jump(merge_blk);
        }

        self.b.switchToBlock(merge_blk);
        try self.b.sealBlock(merge_blk);

        if (!any_reaches_merge) {
            // Both arms diverged (`return`/`break`); emit a dummy terminator so CFG stays valid.
            try self.emitReturnVal(.{ .kind = .void_val, .ty = typeck.TY_VOID });
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        }
        if (result_kind == .agg_ptr) {
            return .{ .kind = .agg_ptr, .ty = result_ty, .val = agg_slot };
        }
        if (result_kind == .slice) {
            return .{
                .kind = .slice,
                .ty = result_ty,
                .val = try self.b.readVar(res_var, merge_blk),
                .len = try self.b.readVar(res_len_var, merge_blk),
            };
        }
        if (result_kind == .scalar) {
            return .{ .kind = .scalar, .ty = result_ty, .val = try self.b.readVar(res_var, merge_blk) };
        }
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    fn bindOptionSomePattern(self: *FnLowerer, pat_node: NodeIndex, scrut: Val) !void {
        const a = self.ast();
        if (a.nodes.items(.tag)[pat_node] == .pat_tuple_struct) {
            const ps = a.nodes.items(.lhs)[pat_node];
            const pe = a.nodes.items(.rhs)[pat_node];
            if (pe > ps) {
                const inner_pat = a.extra_data.items[ps];
                const name = try typeck.extractPatNameSym(self.gpa, self.ws, self.file_id, inner_pat);
                const inner_ty = if (scrut.ty < self.tctx.types.len and self.tctx.types.items(.tag)[scrut.ty] == .option_ty)
                    self.tctx.types.items(.a)[scrut.ty]
                else
                    typeck.TY_USIZE;
                const payload = try self.emitLoadTyped(try self.toScalar(scrut), 8, inner_ty);
                try self.bindVal(name, payload, inner_ty);
            }
        }
    }

    fn lowerMatchExpr(self: *FnLowerer, span_s: u32, span_e: u32, hint_ty: TypeId) anyerror!Val {
        const a = self.ast();
        const items = a.extra_data.items[span_s..span_e];
        if (items.len == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };

        const scrut = try self.lowerExpr(items[0]);
        const arms = items[1..];
        if (arms.len == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };

        const is_option = scrut.ty < self.tctx.types.len and self.tctx.types.items(.tag)[scrut.ty] == .option_ty;
        const merge_blk = try self.b.createBlock();
        const res_var = self.allocVarId();
        const res_len_var = self.allocVarId();
        var agg_slot: ValueId = NONE;
        var res_ty: TypeId = typeck.TY_VOID;
        var res_kind: ValKind = .void_val;
        var any_merged = false;

        if (hint_ty != typeck.TY_ERROR and self.tctx.isAggregate(hint_ty)) {
            const layout = self.tctx.layoutOf(hint_ty);
            agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            res_ty = hint_ty;
            res_kind = .agg_ptr;
        }

        for (arms, 0..) |arm_node, arm_idx| {
            const pat_node = a.nodes.items(.lhs)[arm_node];
            const body_node = a.nodes.items(.rhs)[arm_node];
            const ptag = a.nodes.items(.tag)[pat_node];
            const is_last = (arm_idx + 1 == arms.len);

            const arm_blk = try self.b.createBlock();
            const next_blk = if (!is_last) try self.b.createBlock() else merge_blk;

            // Emit pattern condition test.
            var is_unconditional = is_last or (ptag == .pat_wild);
            if (!is_unconditional) {
                if (is_option) {
                    const tag_v = try self.b.load64(try self.toScalar(scrut), 0);
                    if (ptag == .pat_tuple_struct) {
                        // `Some(x)` -> tag != 0
                        try self.b.branch(tag_v, arm_blk, next_blk);
                    } else {
                        const ptok = a.nodes.items(.main_tok)[pat_node];
                        const ptxt = self.tokSlice(ptok);
                        if (std.mem.eql(u8, ptxt, "None") or std.mem.eql(u8, ptxt, "Option")) {
                            const z = try self.b.constU64(0);
                            const is_none = try self.b.cmp(.cmp_eq, tag_v, z);
                            try self.b.branch(is_none, arm_blk, next_blk);
                        } else {
                            is_unconditional = true;
                        }
                    }
                } else if (ptag == .pat_lit) {
                    const lit_v = try self.lowerLiteral(a.nodes.items(.main_tok)[pat_node], scrut.ty);
                    const eq = try self.b.cmp(.cmp_eq, try self.toScalar(scrut), try self.toScalar(lit_v));
                    try self.b.branch(eq, arm_blk, next_blk);
                } else {
                    is_unconditional = true;
                }
            }

            if (is_unconditional) {
                try self.b.jump(arm_blk);
            }

            // Arm body block
            self.b.switchToBlock(arm_blk);
            try self.b.sealBlock(arm_blk);
            const saved_locals = self.locals.items.len;
            if (is_option and ptag == .pat_tuple_struct) {
                try self.bindOptionSomePattern(pat_node, scrut);
            } else if (!is_option and (ptag == .pat_ident or ptag == .pat_path)) {
                const bname = try typeck.extractPatNameSym(self.gpa, self.ws, self.file_id, pat_node);
                try self.bindVal(bname, scrut, scrut.ty);
            }
            const bv = try self.lowerExprWithHint(body_node, hint_ty);
            self.locals.shrinkRetainingCapacity(saved_locals);

            if (!self.isTerminated()) {
                any_merged = true;
                if (bv.kind == .agg_ptr) {
                    if (agg_slot == NONE) {
                        const layout = self.tctx.layoutOf(bv.ty);
                        agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                        res_ty = bv.ty;
                        res_kind = .agg_ptr;
                    }
                    try self.emitStoreTyped(agg_slot, 0, res_ty, bv);
                } else if (bv.kind == .slice) {
                    try self.b.writeVar(res_var, self.b.current_block, bv.val);
                    try self.b.writeVar(res_len_var, self.b.current_block, bv.len);
                    res_ty = bv.ty;
                    res_kind = .slice;
                } else if (bv.kind == .scalar) {
                    try self.b.writeVar(res_var, self.b.current_block, bv.val);
                    res_ty = bv.ty;
                    res_kind = .scalar;
                }
                try self.b.jump(merge_blk);
            }

            if (is_unconditional) {
                if (!is_last) {
                    // Seal unused `next_blk` with dummy terminator so validator sees clean CFG.
                    self.b.switchToBlock(next_blk);
                    try self.b.sealBlock(next_blk);
                    try self.b.jump(merge_blk);
                }
                break;
            }
            if (!is_last) {
                self.b.switchToBlock(next_blk);
                try self.b.sealBlock(next_blk);
            }
        }

        self.b.switchToBlock(merge_blk);
        try self.b.sealBlock(merge_blk);
        if (!any_merged) {
            try self.emitReturnVal(.{ .kind = .void_val, .ty = typeck.TY_VOID });
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        }
        if (res_kind == .agg_ptr) {
            return .{ .kind = .agg_ptr, .ty = res_ty, .val = agg_slot };
        }
        if (res_kind == .slice) {
            return .{
                .kind = .slice,
                .ty = res_ty,
                .val = try self.b.readVar(res_var, merge_blk),
                .len = try self.b.readVar(res_len_var, merge_blk),
            };
        }
        if (res_kind == .scalar) {
            return .{ .kind = .scalar, .ty = res_ty, .val = try self.b.readVar(res_var, merge_blk) };
        }
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    fn lowerWhileExpr(self: *FnLowerer, cond_node: NodeIndex, body_node: NodeIndex) anyerror!Val {
        const hdr_blk = try self.b.createBlock();
        const body_blk = try self.b.createBlock();
        const exit_blk = try self.b.createBlock();

        try self.b.jump(hdr_blk);

        // Header block (left unsealed until back-edge is emitted!)
        self.b.switchToBlock(hdr_blk);
        const cond_v = try self.lowerExpr(cond_node);
        try self.b.branch(try self.toScalar(cond_v), body_blk, exit_blk);

        // Body block
        self.b.switchToBlock(body_blk);
        try self.b.sealBlock(body_blk);
        try self.loops.append(self.gpa, .{
            .continue_blk = hdr_blk,
            .break_blk = exit_blk,
            .break_var = null,
            .break_ty = typeck.TY_VOID,
            .has_break_val = false,
        });
        _ = try self.lowerBlock(body_node);
        _ = self.loops.pop();
        if (!self.isTerminated()) {
            try self.b.jump(hdr_blk);
        }

        // Now all predecessors of `hdr_blk` and `exit_blk` are known -> seal!
        try self.b.sealBlock(hdr_blk);
        self.b.switchToBlock(exit_blk);
        try self.b.sealBlock(exit_blk);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    fn lowerForExpr(self: *FnLowerer, span_s: u32, span_e: u32) anyerror!Val {
        const a = self.ast();
        const elems = a.extra_data.items[span_s..span_e];
        const pat_node = elems[0];
        const iter_node = elems[1];
        const body_node = elems[2];

        if (a.nodes.items(.tag)[iter_node] != .expr_range) return error.UnsupportedConstruct;
        const r_tok = a.nodes.items(.main_tok)[iter_node];
        const inclusive = self.lexed().tokens.items(.tag)[r_tok] == .dot_dot_eq;
        const r_lhs = a.nodes.items(.lhs)[iter_node];
        const r_rhs = a.nodes.items(.rhs)[iter_node];

        const start_val = try self.lowerExpr(r_lhs);
        const end_val = try self.lowerExprWithHint(r_rhs, start_val.ty);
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
            // Pre-check `start <= end` so empty ranges skip the loop, and check `i == end`
            // BEFORE incrementing in `step_blk` so `end == u64::MAX` / `i64::MAX` never wraps!
            const init_ok = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, start_v, end_v);
            try self.b.branch(init_ok, hdr_blk, exit_blk);

            self.b.switchToBlock(hdr_blk);
            try self.b.jump(body_blk);
        } else {
            try self.b.jump(hdr_blk);
            // Header block (unsealed until step_blk jumps back)
            self.b.switchToBlock(hdr_blk);
            const cur_i = try self.b.readVar(idx_var, hdr_blk);
            const cond = try self.b.cmp(if (signed) .cmp_lt else .cmp_ult, cur_i, end_v);
            try self.b.branch(cond, body_blk, exit_blk);
        }

        // Body block
        self.b.switchToBlock(body_blk);
        try self.b.sealBlock(body_blk);
        const saved_locals = self.locals.items.len;
        const var_name = try typeck.extractPatNameSym(self.gpa, self.ws, self.file_id, pat_node);
        if (var_name != .empty) {
            try self.locals.append(self.gpa, .{
                .name = var_name,
                .kind = .scalar_var,
                .ty = idx_ty,
                .slot_a = idx_var,
            });
        }
        try self.loops.append(self.gpa, .{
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

        // Step block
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

    fn lowerLoopExpr(self: *FnLowerer, body_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
        _ = hint_ty;
        const hdr_blk = try self.b.createBlock();
        const exit_blk = try self.b.createBlock();
        const bvar = self.allocVarId();

        try self.b.jump(hdr_blk);

        self.b.switchToBlock(hdr_blk);
        try self.loops.append(self.gpa, .{
            .continue_blk = hdr_blk,
            .break_blk = exit_blk,
            .break_var = bvar,
            .break_ty = typeck.TY_VOID,
            .has_break_val = false,
        });
        _ = try self.lowerBlock(body_node);
        const lctx = self.loops.pop().?;
        if (!self.isTerminated()) {
            try self.b.jump(hdr_blk);
        }

        try self.b.sealBlock(hdr_blk);
        self.b.switchToBlock(exit_blk);
        try self.b.sealBlock(exit_blk);
        if (lctx.has_break_val) {
            return .{ .kind = .scalar, .ty = lctx.break_ty, .val = try self.b.readVar(bvar, exit_blk) };
        }
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    fn lowerMacroExpr(self: *FnLowerer, start_tok: u32, lhs: u32, rhs: u32) anyerror!Val {
        _ = lhs;
        _ = rhs;
        const mname = self.tokSlice(start_tok);
        // `assert!`, `debug_assert!`, `assert_eq!` are handled as no-op statements when compiling real crate helpers like `Match::new`.
        if (std.mem.eql(u8, mname, "assert") or std.mem.eql(u8, mname, "debug_assert") or std.mem.eql(u8, mname, "assert_eq")) {
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    const PathSegs = struct {
        toks: [8]u32 = undefined,
        len: usize = 0,
    };

    fn collectPathSegments(self: *const FnLowerer, start_tok: u32, end_tok: u32) PathSegs {
        const tok_tags = self.lexed().tokens.items(.tag);
        var out: PathSegs = .{};
        var t = start_tok;
        var angle: u32 = 0;
        while (t < end_tok and t < tok_tags.len) : (t += 1) {
            switch (tok_tags[t]) {
                .lt => angle += 1,
                .gt => {
                    if (angle > 0) angle -= 1;
                },
                .shr => {
                    angle = if (angle >= 2) angle - 2 else 0;
                },
                .colon_colon => {},
                else => {
                    if (angle == 0 and tok_tags[t].isAnyKeywordOrIdent() and out.len < 8) {
                        out.toks[out.len] = t;
                        out.len += 1;
                    }
                },
            }
        }
        return out;
    }
};

fn lowerFunction(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    item_id: ItemId,
    abi: FnAbi,
    opts: LowerOptions,
) !ssa.Function {
    const fi = res.items.items(.file_id)[item_id];
    const node = res.items.items(.ast_node)[item_id];
    const name_sym = res.items.items(.name)[item_id];
    const sig = tctx.fn_sigs.get(item_id).?;
    const sig_params = tctx.fnSigParams(sig);

    var param_ir_types: [8]IrType = @splat(.void);
    var p_idx: usize = 0;
    if (abi.has_sret) {
        param_ir_types[p_idx] = .ptr;
        p_idx += 1;
    }
    for (sig_params) |p| {
        if (p.ty == typeck.TY_VOID) continue;
        if (tctx.isFatSlice(p.ty)) {
            if (p_idx + 2 > 8) return error.TooManyParams;
            param_ir_types[p_idx] = .ptr;
            param_ir_types[p_idx + 1] = .u64;
            p_idx += 2;
        } else {
            if (p_idx + 1 > 8) return error.TooManyParams;
            param_ir_types[p_idx] = if (isPtrType(tctx, p.ty) or tctx.isAggregate(p.ty)) .ptr else .u64;
            p_idx += 1;
        }
    }

    var lowerer = FnLowerer{
        .gpa = gpa,
        .ws = ws,
        .res = res,
        .tctx = tctx,
        .out = out,
        .opts = opts,
        .file_id = fi,
        .item_id = item_id,
        .self_ty = sig.owner_type_id,
        .abi = abi,
        .b = try ssa.SsaBuilder.init(gpa, ws.interner.get(name_sym), param_ir_types[0..p_idx], abi.ssa_ret_type),
        .alloca_blk = 0,
        .body_entry = 1,
    };
    defer lowerer.deinit();

    const alloca_blk = try lowerer.b.createBlock();
    const body_entry = try lowerer.b.createBlock();
    lowerer.alloca_blk = alloca_blk;
    lowerer.body_entry = body_entry;
    lowerer.b.switchToBlock(alloca_blk);
    try lowerer.b.sealBlock(alloca_blk);

    // Materialize incoming parameters in `alloca_blk` (dominates entire function).
    var ssa_p: u8 = 0;
    if (abi.has_sret) {
        lowerer.sret_ptr = try lowerer.b.param(ssa_p);
        ssa_p += 1;
    }
    for (sig_params) |p| {
        if (p.ty == typeck.TY_VOID) continue;
        if (tctx.isFatSlice(p.ty)) {
            const p_val = try lowerer.b.param(ssa_p);
            const l_val = try lowerer.b.param(ssa_p + 1);
            ssa_p += 2;
            const pv = lowerer.allocVarId();
            const lv = lowerer.allocVarId();
            try lowerer.b.writeVar(pv, alloca_blk, p_val);
            try lowerer.b.writeVar(lv, alloca_blk, l_val);
            try lowerer.locals.append(gpa, .{
                .name = p.name,
                .kind = .slice_var,
                .ty = p.ty,
                .slot_a = pv,
                .slot_b = lv,
            });
        } else if (tctx.isAggregate(p.ty) and !p.self_is_ref) {
            const p_val = try lowerer.b.param(ssa_p);
            ssa_p += 1;
            try lowerer.locals.append(gpa, .{
                .name = p.name,
                .kind = .agg_slot,
                .ty = p.ty,
                .slot_a = p_val,
            });
        } else {
            const p_val = try lowerer.b.param(ssa_p);
            ssa_p += 1;
            const vid = lowerer.allocVarId();
            try lowerer.b.writeVar(vid, alloca_blk, p_val);
            try lowerer.locals.append(gpa, .{
                .name = p.name,
                .kind = .scalar_var,
                .ty = p.ty,
                .slot_a = vid,
            });
        }
    }

    // Switch to `body_entry` (left unsealed until `alloca_blk` jumps to it at the end).
    lowerer.b.switchToBlock(body_entry);
    const finfo = lowerer.ast().fnInfo(node);
    const body_val = try lowerer.lowerBlock(finfo.body);
    if (!lowerer.isTerminated()) {
        try lowerer.emitReturnVal(body_val);
    }

    // Connect `alloca_blk -> body_entry` and seal `body_entry` (triggers trivial phi elimination!).
    lowerer.b.switchToBlock(alloca_blk);
    try lowerer.b.jump(body_entry);
    try lowerer.b.sealBlock(body_entry);

    return lowerer.b.finish();
}

fn inferIntLitType(raw: []const u8, hint_ty: TypeId) TypeId {
    if (std.mem.endsWith(u8, raw, "usize")) return typeck.TY_USIZE;
    if (std.mem.endsWith(u8, raw, "isize")) return typeck.TY_ISIZE;
    if (std.mem.endsWith(u8, raw, "u64")) return typeck.TY_U64;
    if (std.mem.endsWith(u8, raw, "i64")) return typeck.TY_I64;
    if (std.mem.endsWith(u8, raw, "u32")) return typeck.TY_U32;
    if (std.mem.endsWith(u8, raw, "i32")) return typeck.TY_I32;
    if (std.mem.endsWith(u8, raw, "u16")) return typeck.TY_U16;
    if (std.mem.endsWith(u8, raw, "i16")) return typeck.TY_I16;
    if (std.mem.endsWith(u8, raw, "u8")) return typeck.TY_U8;
    if (std.mem.endsWith(u8, raw, "i8")) return typeck.TY_I8;
    if (hint_ty >= typeck.TY_U8 and hint_ty <= typeck.TY_ISIZE) return hint_ty;
    return typeck.TY_U64;
}

fn primitiveFromName(name: []const u8) ?TypeId {
    if (std.mem.eql(u8, name, "u8")) return typeck.TY_U8;
    if (std.mem.eql(u8, name, "u16")) return typeck.TY_U16;
    if (std.mem.eql(u8, name, "u32")) return typeck.TY_U32;
    if (std.mem.eql(u8, name, "u64")) return typeck.TY_U64;
    if (std.mem.eql(u8, name, "usize")) return typeck.TY_USIZE;
    if (std.mem.eql(u8, name, "i8")) return typeck.TY_I8;
    if (std.mem.eql(u8, name, "i16")) return typeck.TY_I16;
    if (std.mem.eql(u8, name, "i32")) return typeck.TY_I32;
    if (std.mem.eql(u8, name, "i64")) return typeck.TY_I64;
    if (std.mem.eql(u8, name, "isize")) return typeck.TY_ISIZE;
    return null;
}

fn parseByteOrCharLit(raw: []const u8) u64 {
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
    return s[0];
}

fn unescapeStringLit(gpa: Allocator, raw: []const u8, ttag: lexer.TokenTag) ![]u8 {
    if (ttag == .raw_str_lit or ttag == .raw_byte_str_lit) {
        const first_q = std.mem.indexOfScalar(u8, raw, '"') orelse return gpa.dupe(u8, "");
        const last_q = std.mem.lastIndexOfScalar(u8, raw, '"') orelse return gpa.dupe(u8, "");
        if (last_q <= first_q) return gpa.dupe(u8, "");
        return gpa.dupe(u8, raw[first_q + 1 .. last_q]);
    }
    const first_q = std.mem.indexOfScalar(u8, raw, '"') orelse return gpa.dupe(u8, "");
    const last_q = std.mem.lastIndexOfScalar(u8, raw, '"') orelse return gpa.dupe(u8, "");
    if (last_q <= first_q) return gpa.dupe(u8, "");
    const inner = raw[first_q + 1 .. last_q];
    var buf: std.ArrayListUnmanaged(u8) = .empty;
    errdefer buf.deinit(gpa);
    try buf.ensureTotalCapacity(gpa, inner.len);
    var i: usize = 0;
    while (i < inner.len) : (i += 1) {
        if (inner[i] == '\\' and i + 1 < inner.len) {
            i += 1;
            switch (inner[i]) {
                'n' => try buf.append(gpa, '\n'),
                'r' => try buf.append(gpa, '\r'),
                't' => try buf.append(gpa, '\t'),
                '0' => try buf.append(gpa, 0),
                '\\' => try buf.append(gpa, '\\'),
                '"' => try buf.append(gpa, '"'),
                '\'' => try buf.append(gpa, '\''),
                'x' => {
                    if (i + 2 < inner.len) {
                        const v = std.fmt.parseInt(u8, inner[i + 1 .. i + 3], 16) catch 0;
                        try buf.append(gpa, v);
                        i += 2;
                    }
                },
                else => try buf.append(gpa, inner[i]),
            }
        } else {
            try buf.append(gpa, inner[i]);
        }
    }
    return buf.toOwnedSlice(gpa);
}
