const lower = @import("../../lower.zig");
const ensureClosureFn = lower.ensureClosureFn;
const std = lower.std;
const Allocator = lower.Allocator;
const lexer = lower.lexer;
const parser = lower.parser;
const resolve = lower.resolve;
const typeck = lower.typeck;
const SymId = lower.SymId;
const ItemId = lower.ItemId;
const NodeIndex = lower.NodeIndex;
const TypeId = lower.TypeId;
const ValueId = lower.ValueId;
const VarId = lower.VarId;
const NONE = lower.NONE;
const Diagnostic = lower.Diagnostic;
const substWithUses = lower.substWithUses;
const max_params = lower.max_params;
const Val = lower.Val;
const isPairKind = lower.isPairKind;
const pairKind = lower.pairKind;
const pairLocal = lower.pairLocal;
const LocalBinding = lower.LocalBinding;
const FnLowerer = lower.FnLowerer;
const FnLists = @import("driver/mod.zig").FnLists;
const isSimpleScalarPrim = @import("memory_drops.zig").isSimpleScalarPrim;
const PathSegs = FnLowerer.PathSegs;
const receiverItem = FnLowerer.receiverItem;

pub fn noteError(self: *FnLowerer, kind: []const u8, symbol: []const u8, node: NodeIndex, msg: []const u8) void {
    if (self.last_err_kind != null) return;
    self.last_err_kind = kind;
    self.last_err_symbol = symbol;
    self.last_err_node = node;
    self.last_err_msg = msg;
}

pub fn clearNotedError(self: *FnLowerer) void {
    self.last_err_kind = null;
    self.last_err_symbol = null;
    self.last_err_node = parser.null_node;
    self.last_err_msg = null;
}

pub fn poisonVal(self: *FnLowerer) Allocator.Error!Val {
    const z = if (self.isTerminated()) NONE else try self.b.constU64(0);
    return .{ .kind = .scalar, .ty = typeck.TY_ERROR, .val = z };
}

fn diagnostic(self: *FnLowerer, err: anyerror, fallback_node: NodeIndex) Diagnostic {
    const node = if (self.last_err_node != parser.null_node) self.last_err_node else fallback_node;
    const nodes = self.ast().nodes;
    const starts = self.lexed().tokens.items(.start);
    const tok = if (node < nodes.len) nodes.items(.main_tok)[node] else NONE;
    const before = self.src()[0..if (tok < starts.len) starts[tok] else 0];
    const start = if (std.mem.lastIndexOfScalar(u8, before, '\n')) |i| i + 1 else 0;
    return .{
        .kind = self.last_err_kind orelse @errorName(err),
        .symbol = self.last_err_symbol orelse if (node < nodes.len) @tagName(nodes.items(.tag)[node]) else "",
        .file = self.ws.interner.get(self.ws.files.items(.path)[self.file_id]),
        .fn_name = if (self.item_id < self.res.items.len) self.ws.interner.get(self.res.items.items(.name)[self.item_id]) else "closure",
        .line = @intCast(1 + std.mem.countScalar(u8, before, '\n')),
        .col = @intCast(before.len - start + 1),
        .message = self.last_err_msg orelse "",
    };
}

pub fn recordSingleError(self: *FnLowerer, err: anyerror, fallback_node: NodeIndex) void {
    if (!self.opts.json_errors or self.opts.collect_errors > 1 or self.out.reported_single) return;
    std.debug.print("{f}\n", .{std.json.fmt(diagnostic(self, err, fallback_node), .{})});
    self.out.reported_single = true;
}

pub fn recordRecoveredError(self: *FnLowerer, err: anyerror, fallback_node: NodeIndex) Allocator.Error!bool {
    self.recordSingleError(err, fallback_node);
    if (err == error.OutOfMemory or self.opts.collect_errors <= 1 or self.out.diagnostics.items.len >= self.opts.collect_errors) return false;
    const diag = diagnostic(self, err, fallback_node);
    self.clearNotedError();
    try self.out.addDiagnostic(self.gpa, diag);
    self.recovering = true;
    return true;
}

pub fn deinit(self: *FnLowerer) void {
    self.b.deinit();
    inline for (comptime std.meta.fieldNames(FnLists)) |field_name|
        @field(self, field_name).deinit(self.gpa);
}

pub inline fn ast(self: *const FnLowerer) *const parser.Ast {
    return self.macro_ast orelse &self.ws.files.items(.ast)[self.file_id];
}

pub inline fn lexed(self: *const FnLowerer) *const lexer.LexResult {
    return &self.ws.files.items(.lexed)[self.file_id];
}

pub inline fn src(self: *const FnLowerer) []const u8 {
    return self.ws.files.items(.src)[self.file_id];
}

pub inline fn tokSlice(self: *const FnLowerer, tok: u32) []const u8 {
    return resolve.tokText(self.src(), self.lexed(), tok);
}

// Report the innermost failing node while its macro AST and file are active.
pub fn reportLocation(self: *FnLowerer, node: NodeIndex) void {
    if (!self.opts.print_error or self.reported_location or node == parser.null_node) return;
    const nodes = self.ast().nodes;
    const tok = nodes.items(.main_tok)[node];
    const starts = self.lexed().tokens.items(.start);
    if (tok >= starts.len) return;
    const before = self.src()[0..starts[tok]];
    const line = 1 + std.mem.countScalar(u8, before, '\n');
    const start = if (std.mem.lastIndexOfScalar(u8, before, '\n')) |i| i + 1 else 0;
    const path = self.ws.interner.get(self.ws.files.items(.path)[self.file_id]);
    std.debug.print("{s}:{d}:{d}: {s} at `{s}`\n", .{
        path, line, before.len - start + 1, @tagName(nodes.items(.tag)[node]), self.tokSlice(tok),
    });
    self.reported_location = true;
}

pub inline fn isTerminated(self: *const FnLowerer) bool {
    return self.b.blocks.items[self.b.current_block].terminated;
}

pub fn allocVarId(self: *FnLowerer) VarId {
    const id = self.next_var_id;
    self.next_var_id += 1;
    return id;
}

/// Emits a `stack_alloc` into block 0 (`alloca_blk`) so it strictly dominates every
/// instruction in the function and never grows the stack inside loops.
pub fn emitEntryAlloca(self: *FnLowerer, size_bytes: u32, alignment: u32) !ValueId {
    const saved = self.b.current_block;
    self.b.switchToBlock(self.alloca_blk);
    const slot = try self.b.stackAlloc(@max(size_bytes, 8), @max(alignment, 8));
    self.b.switchToBlock(saved);
    return slot;
}

pub fn lookupLocal(self: *const FnLowerer, name: SymId) ?LocalBinding {
    const index = self.localIndex(name) orelse return null;
    return self.locals.items[index];
}

pub fn localIndex(self: *const FnLowerer, name: SymId) ?usize {
    var i = self.locals.items.len;
    while (i > 0) {
        i -= 1;
        if (self.locals.items[i].name == name) return i;
    }
    return null;
}

pub fn localSubst(self: *const FnLowerer) typeck.TypeSubst {
    return substWithUses(self.subst, &self.use_aliases);
}

pub fn lookupBlockUse(self: *const FnLowerer, sym: SymId) ?ItemId {
    return self.localSubst().lookupBlockUse(sym);
}

pub fn isUnitStruct(self: *const FnLowerer, item: ItemId) bool {
    if (self.res.items.items(.kind)[item] != .struct_def) return false;
    const fi = self.res.items.items(.file_id)[item];
    const node = self.res.items.items(.ast_node)[item];
    return self.ws.files.items(.ast)[fi].unit_structs.contains(node);
}

pub fn lookupScopedConst(self: *const FnLowerer, sym: SymId) ?ItemId {
    if (self.lookupBlockUse(sym)) |id| {
        const k = self.res.items.items(.kind)[id];
        return if (k == .const_def or k == .static_def) id else null;
    }
    if (self.scope != 0) {
        if (self.res.lookupInScope(self.scope, sym)) |id| {
            const k = self.res.items.items(.kind)[id];
            if (k == .const_def or k == .static_def) return id;
            if (self.isUnitStruct(id)) return null;
        }
    }
    if (self.file_id < self.res.file_scopes.items.len) {
        const fscope = self.res.file_scopes.items[self.file_id];
        if (self.res.lookupInScope(fscope, sym)) |id| {
            const k = self.res.items.items(.kind)[id];
            if (k == .const_def or k == .static_def) return id;
            if (self.isUnitStruct(id)) return null;
        }
    }
    return self.res.lookupConst(sym);
}

pub fn lookupScopedEnumVariant(self: *const FnLowerer, sym: SymId) ?struct { enum_ty: TypeId, vloc: typeck.EnumVariantLoc } {
    if (self.lookupBlockUse(sym)) |item| {
        if (self.isUnitStruct(item)) return null;
    }
    var i = self.local_glob_enums.items.len;
    while (i > 0) {
        i -= 1;
        const ty = self.local_glob_enums.items[i];
        if (self.tctx.lookupEnumVariant(ty, sym)) |loc| return .{ .enum_ty = ty, .vloc = loc };
    }
    const scopes_to_check = [_]resolve.ScopeId{
        self.scope,
        if (self.file_id < self.res.file_scopes.items.len) self.res.file_scopes.items[self.file_id] else 0,
    };
    for (scopes_to_check) |sc| {
        if (sc == 0) continue;
        if (self.res.lookupInScope(sc, sym)) |item| {
            if (self.isUnitStruct(item)) return null;
        }
        for (self.res.enumGlobsInScope(sc)) |enum_item| {
            const ety = self.tctx.item_to_type.get(enum_item) orelse continue;
            if (self.tctx.lookupEnumVariant(ety, sym)) |vloc| {
                return .{ .enum_ty = ety, .vloc = vloc };
            }
        }
    }
    return null;
}

pub fn maskToWidth(self: *FnLowerer, val: ValueId, ty: TypeId) !ValueId {
    return switch (ty) {
        typeck.TY_BOOL => self.b.bitAnd(val, try self.b.constU64(1)),
        typeck.TY_U8 => self.b.bitAnd(val, try self.b.constU64(0xFF)),
        typeck.TY_U16 => self.b.bitAnd(val, try self.b.constU64(0xFFFF)),
        typeck.TY_U32 => self.b.bitAnd(val, try self.b.constU64(0xFFFF_FFFF)),
        else => val,
    };
}

pub fn signExtendFromType(self: *FnLowerer, val: ValueId, src_ty: TypeId) !ValueId {
    return switch (src_ty) {
        typeck.TY_I8, typeck.TY_ORDERING => blk: {
            const sh = try self.b.constU64(56);
            break :blk try self.b.asr(try self.b.shl(val, sh), sh);
        },
        typeck.TY_I16 => blk: {
            const sh = try self.b.constU64(48);
            break :blk try self.b.asr(try self.b.shl(val, sh), sh);
        },
        typeck.TY_I32 => blk: {
            const sh = try self.b.constU64(32);
            break :blk try self.b.asr(try self.b.shl(val, sh), sh);
        },
        else => val,
    };
}

pub fn rememberBinding(self: *FnLowerer, value: ValueId, len: ValueId) void {
    const loc = &self.locals.items[self.locals.items.len - 1];
    if (value == NONE or (loc.kind != .scalar_var and len == NONE) or self.mutated_locals.contains(loc.name)) return;
    loc.immutable_val = value;
    loc.immutable_len = len;
}

pub fn readLocal(self: *FnLowerer, loc: LocalBinding) !Val {
    if (loc.iterator_handle) |ptr| return .{ .kind = .scalar, .ty = loc.ty, .val = ptr };
    if (loc.ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = loc.ty };
    return switch (loc.kind) {
        .scalar_var => if (loc.immutable_val != NONE) .{ .kind = .scalar, .ty = loc.ty, .val = loc.immutable_val } else .{
            .kind = .scalar,
            .ty = loc.ty,
            .val = try self.b.readVar(loc.slot_a, self.b.current_block),
        },
        .scalar_slot => try self.emitLoadTyped(loc.slot_a, 0, loc.ty),
        .agg_slot => .{
            .kind = .agg_ptr,
            .ty = loc.ty,
            .val = loc.slot_a,
            .pending_stride = loc.pending_stride,
        },
        .slice_var, .dyn_var, .int128_var => if (loc.immutable_val != NONE and loc.immutable_len != NONE) .{ .kind = pairKind(self.tctx, loc.ty), .ty = loc.ty, .val = loc.immutable_val, .len = loc.immutable_len } else .{
            .kind = pairKind(self.tctx, loc.ty),
            .ty = loc.ty,
            .val = try self.b.readVar(loc.slot_a, self.b.current_block),
            .len = try self.b.readVar(loc.slot_b, self.b.current_block),
        },
        .slice_slot, .dyn_slot, .int128_slot => .{
            .kind = pairKind(self.tctx, loc.ty),
            .ty = loc.ty,
            .val = try self.b.load64(loc.slot_a, 0),
            .len = try self.b.load64(loc.slot_a, 8),
        },
    };
}

// Follow thin references until the target or a built-in unsizing step.
// Each user-defined step can return a pointer unrelated to the receiver.
pub fn coerceReference(self: *FnLowerer, input: Val, ty: TypeId) anyerror!Val {
    if (self.recovering and input.ty == typeck.TY_ERROR) return self.poisonVal();
    if (input.ty == ty) return input;
    if (ty >= self.tctx.types.len or self.tctx.isFatDyn(ty)) return input;
    const target = self.tctx.types.items(.tag)[ty];
    const mutable = target == .ref_mut;
    if (!mutable and target != .ref_imm and ty != typeck.TY_SLICE_U8) return input;

    var v = input;
    var steps: usize = 0;
    while (v.ty != ty and (v.kind == .scalar or v.kind == .slice)) {
        const source = self.tctx.types.items(.tag)[v.ty];
        if (mutable and (source == .ref_imm or v.ty == typeck.TY_SLICE_U8))
            return error.UnsupportedConstruct;
        if (v.kind == .slice) break;
        if (source != .ref_imm and source != .ref_mut) break;
        const inner = self.tctx.derefType(v.ty);
        if (self.tctx.isManuallyDrop(inner) and self.tctx.derefType(ty) != inner) {
            v.ty = try self.tctx.internRef(self.gpa, self.tctx.types.items(.a)[inner], mutable);
            continue;
        }
        // Only unresolved zero-length arrays can acquire an element type
        // here. Rebuild the dangling pointer with the target alignment.
        if (self.tctx.types.items(.tag)[inner] == .array and self.tctx.types.items(.b)[inner] == 0 and
            self.tctx.types.items(.a)[inner] == typeck.TY_ERROR)
        {
            const dst = self.tctx.derefType(ty);
            const elem = self.arrayElemHint(ty);
            if (elem != typeck.TY_ERROR and dst != typeck.TY_STR and
                (self.tctx.isFatSlice(ty) or (self.tctx.types.items(.tag)[dst] == .array and self.tctx.types.items(.b)[dst] == 0)))
            {
                const data = try self.b.constU64(self.tctx.layoutOf(elem).@"align");
                if (self.tctx.isFatSlice(ty))
                    return .{ .kind = .slice, .ty = ty, .val = data, .len = try self.b.constU64(0) };
                return .{ .kind = .scalar, .ty = ty, .val = data };
            }
        }
        if (self.tctx.isDstRef(ty) and self.tctx.types.items(.tag)[inner] == .struct_ty) {
            const dst = self.tctx.derefType(ty);
            if (receiverItem(self.tctx, inner) != receiverItem(self.tctx, dst)) return error.UnsupportedConstruct;
            const tail = self.tctx.sliceTail(dst) orelse return error.UnsupportedConstruct;
            for (0..tail.index) |i| {
                const src_field = self.tctx.lookupStructFieldByIndex(inner, @intCast(i)) orelse return error.UnsupportedConstruct;
                const dst_field = self.tctx.lookupStructFieldByIndex(dst, @intCast(i)) orelse return error.UnsupportedConstruct;
                if (src_field.ty != dst_field.ty or src_field.offset != dst_field.offset) return error.UnsupportedConstruct;
            }
            const array = self.tctx.lookupStructFieldByIndex(inner, tail.index) orelse return error.UnsupportedConstruct;
            if (array.offset != tail.offset or self.tctx.types.items(.tag)[array.ty] != .array or
                self.tctx.types.items(.a)[array.ty] != self.tctx.types.items(.a)[tail.ty]) return error.UnsupportedConstruct;
            return .{ .kind = .slice, .ty = ty, .val = v.val, .len = try self.b.constU64(self.tctx.types.items(.b)[array.ty]) };
        }
        if (inner == self.tctx.derefType(ty) and ty != typeck.TY_SLICE_U8) {
            v.ty = ty;
            return v;
        }
        switch (self.tctx.types.items(.tag)[inner]) {
            .array, .vec_ty, .string_ty, .cow_ty => {
                if (mutable and self.tctx.types.items(.tag)[inner] == .cow_ty)
                    return error.UnsupportedConstruct;
                break;
            },
            .struct_ty, .box_ty, .ref_imm, .ref_mut => {},
            else => break,
        }
        if (steps == 8) return error.UnsupportedConstruct;
        v = try self.derefPayload(v.val, inner, mutable);
        steps += 1;
    }
    if (steps != 0 and v.ty != ty and !self.tctx.isFatSlice(ty)) return error.UnsupportedConstruct;
    return v;
}

pub fn coercePair(self: *FnLowerer, original: Val, ty: TypeId) anyerror!Val {
    if (original.ty == ty and original.kind == .scalar and isSimpleScalarPrim(ty)) return original;
    if (self.recovering and original.ty == typeck.TY_ERROR) return self.poisonVal();
    const v = try self.coerceReference(original, ty);
    if (v.kind == .void_val or v.ty == ty and isPairKind(v.kind)) return v;
    // Consume local adapters while their closure bindings are still in scope.
    if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .vec_ty and
        self.tctx.types.items(.b)[ty] == 1 and (self.iterators.contains(v.val) or self.storedIterator(v.ty) != null))
        return self.iteratorArgument(v, self.bufferElem(ty));
    const function_pointer = ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .fn_ptr and
        self.tctx.types.items(.tag)[v.ty] == .closure_ty;
    if (function_pointer or (self.tctx.isFatDyn(ty) and self.tctx.types.items(.tag)[self.tctx.derefType(ty)] == .dyn_callable)) {
        const source_kind = self.tctx.types.items(.tag)[v.ty];
        const target_kind = self.tctx.types.items(.tag)[ty];
        if (!function_pointer and source_kind != target_kind and !(target_kind == .ref_imm and source_kind == .ref_mut)) return error.UnsupportedConstruct;
        if (target_kind == .box_ty and self.tctx.types.items(.b)[v.ty] != self.tctx.types.items(.b)[ty])
            return error.UnsupportedConstruct;
        const source_tag = self.tctx.types.items(.tag)[self.tctx.derefType(v.ty)];
        if (source_tag == .dyn_callable) {
            // A handle and a boxed Fn can share an ABI without sharing a nominal type.
            const source_sym = self.tctx.dynTraitSym(v.ty) orelse return error.UnsupportedConstruct;
            const target_sym = self.tctx.dynTraitSym(ty) orelse return error.UnsupportedConstruct;
            if (source_sym != target_sym and
                (std.mem.eql(u8, self.ws.interner.get(source_sym), typeck.TypeContext.join_handle_name) or
                    std.mem.eql(u8, self.ws.interner.get(target_sym), typeck.TypeContext.join_handle_name)))
                return error.UnsupportedConstruct;
            if (v.kind != .dyn_obj) return error.UnsupportedConstruct;
            const rows = self.tctx.types.items(.a);
            if (rows[self.tctx.derefType(v.ty)] != rows[self.tctx.derefType(ty)]) return error.UnsupportedConstruct;
            return .{ .kind = .dyn_obj, .ty = ty, .val = v.val, .len = v.len };
        }
        const signature = if (function_pointer) ty else self.tctx.types.items(.a)[self.tctx.derefType(ty)];
        if (source_tag == .fn_ptr and (source_kind == .ref_imm or source_kind == .ref_mut)) {
            if (self.tctx.derefType(v.ty) != signature) return error.UnsupportedConstruct;
            // A null environment requests the ordinary function ABI.
            return .{ .kind = .dyn_obj, .ty = ty, .val = try self.b.constU64(0), .len = try self.b.load64(v.val, 0) };
        }
        if (source_tag != .closure_ty) return error.UnsupportedConstruct;
        const start = self.tctx.types.items(.a)[signature];
        const count = self.tctx.types.items(.b)[signature];
        if (count >= max_params) return error.TooManyParams;
        var inputs: [max_params]TypeId = undefined;
        @memcpy(inputs[0..count], self.tctx.extra_types.items[start + 1 .. start + 1 + count]);
        const closure_id = self.tctx.types.items(.a)[self.tctx.derefType(v.ty)];
        const record = self.out.closures.items[closure_id];
        const syntax = record.macro_ast orelse &self.ws.files.items(.ast)[record.file_id];
        if (syntax.closureInfo(record.node).param_count != count) return error.UnsupportedConstruct;
        const target = try ensureClosureFn(self.gpa, self.ws, self.res, self.tctx, self.out, closure_id, inputs[0..count], self.tctx.extra_types.items[start], if (function_pointer) .function_pointer else .environment);
        const first: usize = @intFromBool(!function_pointer);
        for (inputs[0..count], first..) |input, i| {
            if (self.out.fn_specs.items[target].params[i].ty != input) return error.UnsupportedConstruct;
        }
        if (function_pointer) return .{ .kind = .scalar, .ty = ty, .val = try self.b.fnPtr(target) };
        return .{ .kind = .dyn_obj, .ty = ty, .val = v.val, .len = try self.b.fnPtr(target) };
    }
    if (v.kind == .slice and self.tctx.isFatSlice(ty)) {
        // Unsizing belongs at each element store. Reinterpreting an
        // existing slice cannot change its stride or its vtable slots.
        const expected = self.tctx.sliceElemType(ty) orelse return error.UnsupportedConstruct;
        const actual = self.tctx.sliceElemType(v.ty) orelse return error.UnsupportedConstruct;
        if (self.tctx.isFatSlice(expected) != self.tctx.isFatSlice(actual)) return error.UnsupportedConstruct;
        if ((self.tctx.isFatDyn(expected) or self.tctx.isFatDyn(actual)) and expected != actual)
            return error.UnsupportedConstruct;
        return v;
    }
    // A borrowed aggregate occupies one pointer slot. Copying the first
    // word of its payload into that slot would turn data into an address.
    if (v.kind == .agg_ptr and ty < self.tctx.types.len and !self.tctx.isFatDyn(ty) and
        (self.tctx.types.items(.tag)[ty] == .ref_imm or self.tctx.types.items(.tag)[ty] == .ref_mut) and
        self.tctx.derefType(ty) == v.ty)
        return .{ .kind = .scalar, .ty = ty, .val = v.val };
    if (self.tctx.isFatSlice(ty) and (v.kind == .scalar or v.kind == .agg_ptr)) {
        const inner = self.tctx.derefType(v.ty);
        // A reference to a slice descriptor already points at the pair.
        if (inner != v.ty and inner == ty and v.kind == .scalar) return self.emitLoadTyped(v.val, 0, ty);
        if (inner < self.tctx.types.len and (self.tctx.types.items(.tag)[inner] == .array or
            self.tctx.types.items(.tag)[inner] == .vec_ty or self.tctx.types.items(.tag)[inner] == .string_ty or
            self.tctx.types.items(.tag)[inner] == .cow_ty))
        {
            var view = try self.coerceToByteSlice(v);
            if (self.tctx.sliceElemType(ty) != self.tctx.sliceElemType(view.ty) or
                (self.tctx.derefType(ty) == typeck.TY_STR and self.tctx.types.items(.tag)[inner] != .string_ty and
                    self.tctx.derefType(view.ty) != typeck.TY_STR)) return error.UnsupportedConstruct;
            view.ty = ty;
            return view;
        }
    }
    if (self.tctx.isInt128(ty)) return self.widen(v, ty);
    if (self.tctx.isFatDyn(ty)) return self.coerceToDynTrait(v, ty);
    return v;
}

pub fn bindVal(self: *FnLowerer, name: SymId, input: Val, declared_ty: TypeId) !void {
    if (self.recovering and input.ty == typeck.TY_ERROR) {
        if (name == .empty) return;
        const vid = self.allocVarId();
        const z = try self.poisonVal();
        try self.b.writeVar(vid, self.b.current_block, z.val);
        try self.locals.append(self.gpa, .{ .name = name, .kind = .scalar_var, .ty = typeck.TY_ERROR, .slot_a = vid });
        return;
    }
    const val = try self.coercePair(input, declared_ty);
    if (name == .empty) return;
    const eff_ty = if (declared_ty != typeck.TY_ERROR and declared_ty != typeck.TY_VOID) declared_ty else val.ty;
    const needs_slot = self.slot_locals.contains(name) or self.tctx.types.items(.tag)[eff_ty] == .box_ty;

    switch (val.kind) {
        .slice, .int128, .dyn_obj => {
            if (needs_slot) {
                const slot = try self.emitEntryAlloca(16, 8);
                try self.b.store64(slot, val.val, 0);
                try self.b.store64(slot, val.len, 8);
                try self.locals.append(self.gpa, .{
                    .name = name,
                    .kind = pairLocal(self.tctx, eff_ty, true),
                    .ty = eff_ty,
                    .slot_a = slot,
                });
            } else {
                const pv = self.allocVarId();
                const lv = self.allocVarId();
                try self.b.writeVar(pv, self.b.current_block, val.val);
                try self.b.writeVar(lv, self.b.current_block, val.len);
                try self.locals.append(self.gpa, .{
                    .name = name,
                    .kind = pairLocal(self.tctx, eff_ty, false),
                    .ty = eff_ty,
                    .slot_a = pv,
                    .slot_b = lv,
                });
                rememberBinding(self, val.val, val.len);
            }
        },
        .agg_ptr => {
            // Copy aggregate into a dedicated local stack slot so mutations don't alias temporaries,
            // unless `val.val` is already an unowned fresh temporary `stack_alloc` (NRVO copy elision).
            const layout = self.tctx.layoutOf(eff_ty);
            const can_elide = blk: {
                if (val.val >= self.b.insts.len) break :blk false;
                if (self.b.insts.items(.op)[val.val] != .stack_alloc) break :blk false;
                if (self.b.insts.items(.lhs)[val.val] < layout.size) break :blk false;
                for (self.locals.items) |loc| {
                    if (loc.slot_a == val.val or loc.slot_b == val.val) break :blk false;
                }
                break :blk true;
            };
            const slot = if (can_elide) val.val else blk: {
                const s = try self.emitEntryAlloca(layout.size, layout.@"align");
                try self.emitStoreTyped(s, 0, eff_ty, val);
                break :blk s;
            };
            try self.locals.append(self.gpa, .{
                .name = name,
                .kind = .agg_slot,
                .ty = eff_ty,
                .slot_a = slot,
                .pending_stride = val.pending_stride,
            });
        },
        .scalar => {
            if (needs_slot) {
                const slot = try self.emitEntryAlloca(8, 8);
                try self.b.store64(slot, val.val, 0);
                try self.locals.append(self.gpa, .{
                    .name = name,
                    .kind = .scalar_slot,
                    .ty = eff_ty,
                    .slot_a = slot,
                });
            } else {
                const vid = self.allocVarId();
                try self.b.writeVar(vid, self.b.current_block, val.val);
                try self.locals.append(self.gpa, .{
                    .name = name,
                    .kind = .scalar_var,
                    .ty = eff_ty,
                    .slot_a = vid,
                });
                rememberBinding(self, val.val, NONE);
            }
            // A load or loop phi has a different SSA id than the borrowed cursor.
            if (self.iterators.contains(val.val)) self.locals.items[self.locals.items.len - 1].iterator_handle = val.val;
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

pub fn collectPathSegments(self: *const FnLowerer, start_tok: u32, end_tok: u32) PathSegs {
    return pathSegments(self.lexed(), start_tok, end_tok);
}

pub fn pathSegments(l: *const lexer.LexResult, start_tok: u32, end_tok: u32) PathSegs {
    const tok_tags = l.tokens.items(.tag);
    var out: PathSegs = .{ .start = start_tok };
    var t = start_tok;
    // A qualified single type <T>::item names the same owner as T::item.
    // Keep <T as Trait>::item and generic arguments on their qualified path.
    if (end_tok - start_tok >= 5 and tok_tags[t] == .lt and
        tok_tags[t + 1].isAnyKeywordOrIdent() and tok_tags[t + 2] == .gt and
        tok_tags[t + 3] == .colon_colon)
    {
        out.toks[0] = t + 1;
        out.len = 1;
        t += 4;
    }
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
