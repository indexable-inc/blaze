const root = @import("../lower.zig");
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
const ValueId = root.ValueId;
const BlockId = root.BlockId;
const VarId = root.VarId;
const NONE = root.NONE;
const MonoFnSpec = root.MonoFnSpec;
const CaptureField = root.CaptureField;
const Val = root.Val;
const LocalKind = root.LocalKind;
const pairLocal = root.pairLocal;
const LocalBinding = root.LocalBinding;
const ensureBytesEqFn = root.ensureBytesEqFn;
const FnLowerer = root.FnLowerer;
const receiverItem = FnLowerer.receiverItem;
const pair128 = FnLowerer.pair128;
const collectSlotLocalsInBody = root.collectSlotLocalsInBody;

// ptr starts a scalar in a valid str. Redirect unused loads to the lead byte.
pub fn readScalarAt(self: *FnLowerer, ptr: ValueId) !struct { ch: Val, width: ValueId } {
    const b = &self.b;
    const lead = try b.load8(ptr, 0);
    var width = try b.constU64(1);
    var cp = lead;
    inline for (.{ 0xc0, 0xe0, 0xf0 }, 0..) |threshold, i| {
        const longer = try b.cmp(.cmp_ule, try b.constU64(threshold), lead);
        width = try b.select(.u64, longer, try b.constU64(i + 2), width);
        cp = try b.select(.u64, longer, try b.bitAnd(lead, try b.constU64(31 >> i)), cp);
    }
    inline for (1..4) |i| {
        const offset = try b.constU64(i);
        const more = try b.cmp(.cmp_ult, offset, width);
        const at = try b.select(.u64, more, offset, try b.constU64(0));
        const byte = try b.load8(try b.gep(ptr, at, 1), 0);
        const extended = try b.bitOr(try b.shl(cp, try b.constU64(6)), try b.bitAnd(byte, try b.constU64(63)));
        cp = try b.select(.u64, more, extended, cp);
    }
    return .{ .ch = .{ .kind = .scalar, .ty = typeck.TY_CHAR, .val = cp }, .width = width };
}

// Local adapters contain SSA cursors, not ABI values. Inline their borrowers
// with a separate lexical environment but the same builder and cursor table.
pub const IteratorFrame = struct {
    iterator_caller: ?*IteratorFrame = null,
    file_id: FileId,
    scope: resolve.ScopeId,
    item_id: ItemId,
    self_ty: TypeId,
    subst: typeck.TypeSubst,
    macro_ast: ?*const parser.Ast = null,
    locals: std.ArrayListUnmanaged(LocalBinding) = .empty,
    local_glob_enums: std.ArrayListUnmanaged(TypeId) = .empty,
    use_aliases: resolve.UseAliases = .empty,
    slot_locals: std.AutoHashMapUnmanaged(SymId, void) = .empty,

    pub fn exchange(frame: *IteratorFrame, lower: *FnLowerer) void {
        std.mem.swap(?*IteratorFrame, &frame.iterator_caller, &lower.iterator_caller);
        std.mem.swap(FileId, &frame.file_id, &lower.file_id);
        std.mem.swap(resolve.ScopeId, &frame.scope, &lower.scope);
        std.mem.swap(ItemId, &frame.item_id, &lower.item_id);
        std.mem.swap(TypeId, &frame.self_ty, &lower.self_ty);
        std.mem.swap(typeck.TypeSubst, &frame.subst, &lower.subst);
        std.mem.swap(?*const parser.Ast, &frame.macro_ast, &lower.macro_ast);
        std.mem.swap(std.ArrayListUnmanaged(LocalBinding), &frame.locals, &lower.locals);
        std.mem.swap(std.ArrayListUnmanaged(TypeId), &frame.local_glob_enums, &lower.local_glob_enums);
        std.mem.swap(resolve.UseAliases, &frame.use_aliases, &lower.use_aliases);
        std.mem.swap(std.AutoHashMapUnmanaged(SymId, void), &frame.slot_locals, &lower.slot_locals);
    }
};

pub fn inlineIteratorCall(self: *FnLowerer, spec: *const MonoFnSpec, recv: ?Val, args: []const Val) anyerror!Val {
    var parent = self.iterator_caller;
    while (parent) |frame| : (parent = frame.iterator_caller) {
        if (frame.item_id == spec.item_id) return error.UnsupportedConstruct;
    }
    if (self.item_id == spec.item_id) return error.UnsupportedConstruct;
    var frame: IteratorFrame = .{
        .file_id = spec.file_id,
        .scope = self.res.items.items(.scope)[spec.item_id],
        .item_id = spec.item_id,
        .self_ty = spec.self_ty,
        .subst = spec.subst,
    };
    frame.exchange(self);
    self.iterator_caller = &frame;
    defer {
        self.locals.deinit(self.gpa);
        self.local_glob_enums.deinit(self.gpa);
        self.use_aliases.deinit(self.gpa);
        self.slot_locals.deinit(self.gpa);
        frame.exchange(self);
    }
    if (self.res.declaring_block.get(spec.item_id)) |block| try self.bindEnclosingItems(block);
    const info = self.ast().fnInfo(self.res.items.items(.ast_node)[spec.item_id]);
    try collectSlotLocalsInBody(self.gpa, self.ws, self.file_id, self.ast(), info.body, &self.slot_locals);
    var index: usize = 0;
    for (info.params, 0..) |param, i| {
        const pat = self.ast().nodes.items(.lhs)[param];
        const formal = spec.params[i];
        if (formal.is_self) {
            try self.bindVal(formal.name, recv orelse return error.UnsupportedConstruct, formal.ty);
            continue;
        }
        if (index >= args.len) return error.UnsupportedConstruct;
        const arg = args[index];
        index += 1;
        try self.bindPattern(pat, arg, if (self.iterators.contains(arg.val)) arg.ty else formal.ty);
    }
    return self.lowerInlineBody(info.body, spec.ret_ty);
}

// Iterator callbacks can outlive the macro expansion that parsed their nodes.
pub const IterCallable = struct {
    environment: ?Val = null,
    node: NodeIndex,
    macro_ast: ?*const parser.Ast,
    owner: ItemId,
    receiver: ?LocalBinding = null,
    receiver_ty: TypeId = typeck.TY_ERROR,

    pub fn invoke(call: IterCallable, lower: *FnLowerer, arg: ?Val, hint: TypeId) anyerror!Val {
        return call.invokeWithEnv(lower, arg, hint, call.environment);
    }

    pub fn invokeWithEnv(call: IterCallable, lower: *FnLowerer, arg: ?Val, hint: TypeId, env: ?Val) anyerror!Val {
        if (lower.item_id != call.owner) {
            // A returned adapter can outlive its producer's inline frame.
            // Keep the receiver binding, never a pointer to the old stack frame.
            if (call.receiver) |receiver| {
                const method = try root.resolveFnSpec(lower.gpa, lower.ws, lower.res, lower.tctx, call.owner, call.receiver_ty, @splat(typeck.TY_ERROR), @splat(0), true);
                var producer: IteratorFrame = .{
                    .file_id = method.file_id,
                    .scope = lower.res.items.items(.scope)[call.owner],
                    .item_id = call.owner,
                    .self_ty = method.self_ty,
                    .subst = method.subst,
                };
                producer.exchange(lower);
                defer {
                    producer.exchange(lower);
                    producer.locals.deinit(lower.gpa);
                    producer.local_glob_enums.deinit(lower.gpa);
                    producer.use_aliases.deinit(lower.gpa);
                    producer.slot_locals.deinit(lower.gpa);
                }
                try lower.locals.append(lower.gpa, receiver);
                return call.invokeWithEnv(lower, arg, hint, env);
            }
            const frame = lower.iterator_caller orelse return error.UnsupportedConstruct;
            frame.exchange(lower);
            defer frame.exchange(lower);
            return call.invokeWithEnv(lower, arg, hint, env);
        }
        const saved = lower.macro_ast;
        lower.macro_ast = call.macro_ast;
        defer lower.macro_ast = saved;
        const mark = lower.locals.items.len;
        defer lower.locals.shrinkRetainingCapacity(mark);
        if (env) |source| {
            const cid = lower.tctx.types.items(.a)[source.ty];
            try lower.bindCaptures(source.val, lower.out.closures.items[cid].captures.items);
        }
        if (arg) |value| {
            if (try associatedCallback(lower, call.node, value)) |result| return result;
            return lower.invokeInlineCallable(call.node, value, hint);
        }
        return lower.invokeInlineCallableZero(call.node, hint);
    }
};

fn associatedCallback(self: *FnLowerer, node: NodeIndex, arg: Val) anyerror!?Val {
    const nodes = self.ast().nodes;
    if (nodes.items(.tag)[node] != .expr_path) return null;
    const path = self.collectPathSegments(nodes.items(.lhs)[node], nodes.items(.rhs)[node]);
    if (path.len < 2) return null;
    const owner = self.tokSlice(path.toks[path.len - 2]);
    const name = self.tokSlice(path.toks[path.len - 1]);
    const eq = std.mem.eql;
    const tc = self.tctx;
    const input_ty = tc.derefAll(arg.ty);
    const string_view = eq(u8, owner, "String") and eq(u8, name, "as_str") and
        input_ty < tc.types.len and tc.types.items(.tag)[input_ty] == .string_ty;
    if (!string_view and try self.scopedOwner(path) != null) return null;
    if (root.primitiveFromName(owner)) |ty| {
        if (tc.isInt(ty) and (eq(u8, name, "to_le_bytes") or eq(u8, name, "to_be_bytes") or eq(u8, name, "to_ne_bytes"))) {
            const value = try self.loadThroughRefs(arg);
            if (value.ty != ty) return null;
            return self.integerMethod(value, name, &.{});
        }
    }
    if (!eq(u8, name, "as_ref") and !eq(u8, name, "as_str") and !eq(u8, name, "as_slice") and
        !eq(u8, name, "to_owned") and !eq(u8, name, "is_none") and !eq(u8, name, "is_some")) return null;
    // Stop at the owner to preserve the pointer and metadata of fat boxes.
    var value = arg;
    while (value.kind == .scalar and value.ty < tc.types.len) {
        const tag = tc.types.items(.tag)[value.ty];
        if (tag != .ref_imm and tag != .ref_mut) break;
        value = try self.emitLoadTyped(value.val, 0, tc.derefType(value.ty));
    }
    if (value.ty >= tc.types.len) return null;
    const tag = tc.types.items(.tag)[value.ty];
    if (tag == .box_ty and eq(u8, name, "as_ref") and (eq(u8, owner, "Box") or eq(u8, owner, "Arc") or eq(u8, owner, "Rc"))) {
        value.ty = try tc.internRef(self.gpa, tc.derefType(value.ty), false);
        return value;
    }
    if (tag == .string_ty and eq(u8, owner, "String") and eq(u8, name, "as_str")) {
        var bytes = try self.coerceToByteSlice(value);
        bytes.ty = try tc.internRef(self.gpa, typeck.TY_STR, false);
        return bytes;
    }
    if (tag == .vec_ty and eq(u8, owner, "Vec") and eq(u8, name, "as_slice"))
        return try self.coerceToByteSlice(value);
    if (tc.derefAll(value.ty) == typeck.TY_STR and eq(u8, owner, "str") and eq(u8, name, "to_owned"))
        return try self.copyBuffer(try tc.internString(self.gpa), value);
    if (tag == .option_ty and eq(u8, owner, "Option")) {
        if (eq(u8, name, "is_none") or eq(u8, name, "is_some")) {
            const expected = try self.b.constU64(@intFromBool(eq(u8, name, "is_some")));
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, try self.b.load64(value.val, 0), expected) };
        }
        if (eq(u8, name, "as_ref")) {
            const ref = try tc.internRef(self.gpa, tc.types.items(.a)[value.ty], false);
            const opt = try self.emitOptionNone(try tc.internOption(self.gpa, ref));
            try self.b.store64(opt.val, try self.b.load64(value.val, 0), 0);
            try self.b.store64(opt.val, try self.b.gep(value.val, try self.b.constU64(8), 1), 8);
            return opt;
        }
    }
    return null;
}

pub fn iterCallable(self: *FnLowerer, node: NodeIndex) IterCallable {
    var call: IterCallable = .{ .node = node, .macro_ast = self.macro_ast, .owner = self.item_id };
    if (self.iterator_caller != null and self.locals.items.len == 1 and self.self_ty != typeck.TY_ERROR) {
        if (self.ws.interner.lookup("self")) |sym| {
            call.receiver = self.lookupLocal(sym);
            call.receiver_ty = self.self_ty;
        }
    }
    return call;
}

pub const IterMode = union(enum) {
    char_indices,
    whitespace,
    elements,
    chunks: struct { width: ValueId, exact: bool },
    windows: ValueId,
    split: struct { pattern: ?Val = null, pred: IterCallable, delimiter: ?ValueId = null, done: VarId, kind: enum { plain, lines, terminator, inclusive, match_indices, matches }, started: ?VarId = null, yield_path_buf: bool = false },
};

// State fields are laid out once while translating producer SSA into the
// helper's SSA. Only mutable cursor words need writing back on return.
const LazyState = struct {
    parent: *FnLowerer,
    child: *FnLowerer,
    ptr: ValueId,
    size: u32 = 0,
    fields: std.ArrayListUnmanaged(struct { offset: u32, value: Val, cursor: ?VarId }) = .empty,

    fn field(s: *LazyState, v: Val, cursor: ?VarId) !Val {
        const layout = s.parent.tctx.layoutOf(v.ty);
        const offset = std.mem.alignForward(u32, s.size, @max(layout.@"align", 8));
        s.size = offset + @max(layout.size, 8);
        try s.fields.append(s.parent.gpa, .{ .offset = offset, .value = v, .cursor = cursor });
        return s.child.emitLoadTyped(s.ptr, offset, v.ty);
    }

    fn word(s: *LazyState, v: ValueId) !ValueId {
        return (try s.field(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = v }, null)).val;
    }

    fn counter(s: *LazyState, id: VarId) !VarId {
        const fresh = s.child.allocVarId();
        const initial = try s.parent.b.readVar(id, s.parent.b.current_block);
        const loaded = try s.field(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = initial }, fresh);
        try s.child.b.writeVar(fresh, s.child.b.current_block, loaded.val);
        return fresh;
    }

    fn capture(s: *LazyState, call: *IterCallable) !void {
        const parent = s.parent;
        const saved = parent.macro_ast;
        parent.macro_ast = call.macro_ast;
        defer parent.macro_ast = saved;
        if (parent.ast().nodes.items(.tag)[call.node] == .expr_closure)
            call.environment = try s.field(try parent.lowerClosureExpr(call.node), null);
    }

    fn adapters(s: *LazyState, last: ?usize) anyerror!?usize {
        var stage = s.parent.adapters.items[last orelse return null];
        stage.previous = try s.adapters(stage.previous);
        switch (stage.op) {
            .copy => {},
            .filter, .map, .filter_map, .take_while => |*call| try s.capture(call),
            .skip_while => |*op| {
                op.active = try s.counter(op.active);
                try s.capture(&op.pred);
            },
            .step => |*op| {
                op.skip = try s.counter(op.skip);
                op.width = try s.word(op.width);
            },
            .enumerate => |*op| op.counter = try s.counter(op.counter),
            .skip, .take => |*id| id.* = try s.counter(id.*),
            .zip => |*other| try s.translate(other),
        }
        try s.child.adapters.append(s.child.gpa, stage);
        return s.child.adapters.items.len - 1;
    }

    fn translate(s: *LazyState, spec: *IterSpec) anyerror!void {
        const tc = s.parent.tctx;
        const ty = tc.derefAll(spec.source.ty);
        if (spec.builtin == .none and spec.next_fn == null) {
            // Collection sources have already been projected to (base, length).
            const tag = tc.types.items(.tag)[ty];
            if (tag == .array and !spec.borrow or s.parent.isDeque(ty) or (tag == .range_ty and tc.isInt128(tc.types.items(.a)[ty]))) {
                spec.source.val = (try s.field(.{ .kind = .agg_ptr, .ty = ty, .val = spec.source.val }, null)).val;
            } else spec.source.val = try s.word(spec.source.val);
            spec.source.len = try s.word(spec.source.len);
        } else if (spec.source.kind != .void_val) spec.source = try s.field(spec.source, null);
        if (spec.builtin == .repeat_with) try s.capture(&spec.builtin.repeat_with);
        if (spec.full_span) |id| spec.full_span = try s.counter(id);
        spec.index = try s.counter(spec.index);
        spec.end = if (spec.next_fn == null) try s.counter(spec.end) else try s.child.iteratorCounter();
        if (spec.cycle) spec.cycle_start = try s.word(spec.cycle_start);
        spec.last = try s.adapters(spec.last);
    }
};

fn canReify(self: *FnLowerer, spec: IterSpec) bool {
    if (spec.flat_map != null or spec.set_op != null or spec.mode != .elements) return false;
    switch (spec.builtin) {
        .chain, .local_peek, .buf_lines, .path_ancestors => return false,
        else => {},
    }
    var cursor = spec.last;
    while (cursor) |index| {
        const stage = self.adapters.items[index];
        if (stage.op == .zip and !canReify(self, stage.op.zip)) return false;
        cursor = stage.previous;
    }
    return true;
}

pub fn reifyLazyIterator(self: *FnLowerer, original: IterSpec, item_hint: TypeId) anyerror!?Val {
    if (!canReify(self, original)) return null;
    if (original.builtin == .dyn_iter and original.last == null) return original.source;
    const name = "__blaze_lazy_iter_next";
    const id = try root.appendRuntimeHelper(self.gpa, self.out, .{ .name = name }, 2, .void);
    var child = try self.helperBody(id, self.self_ty, name, &.{ .ptr, .ptr });
    defer child.deinit();
    child.subst = self.subst;
    child.use_aliases = try self.use_aliases.clone(self.gpa);
    child.local_glob_enums = try self.local_glob_enums.clone(self.gpa);
    const dest = try child.b.param(0);
    var state = LazyState{ .parent = self, .child = &child, .ptr = try child.b.param(1) };
    defer state.fields.deinit(self.gpa);
    child.b.switchToBlock(child.body_entry);
    var spec = original;
    spec.item_hint = item_hint;
    try state.translate(&spec);
    const hint = if (item_hint == typeck.TY_ERROR) typeck.TY_ERROR else try self.tctx.internOption(self.gpa, item_hint);
    const result = try child.consumeIterator(spec, .next, hint);
    try child.emitStoreTyped(dest, 0, result.ty, result);
    const ptr = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(state.size)});
    for (state.fields.items) |field| {
        try self.emitStoreTyped(ptr, field.offset, field.value.ty, field.value);
        if (field.cursor) |cursor| try child.b.store64(state.ptr, try child.b.readVar(cursor, child.b.current_block), field.offset);
    }
    _ = try child.finishHelperBody(id, null);
    const offset = try self.out.module.addVtable(self.gpa, &.{id});
    const item = self.tctx.types.items(.a)[result.ty];
    const trait = try self.tctx.internDynTrait(self.gpa, try self.ws.interner.intern(self.gpa, "Iterator"), item);
    return .{ .kind = .dyn_obj, .ty = try self.tctx.internBox(self.gpa, trait), .val = ptr, .len = try self.b.strPtr(offset, 4) };
}

pub const IterSpec = struct {
    // Equal wrapping offsets denote either zero or 2^64 remaining elements.
    full_span: ?VarId = null,
    unbounded: bool = false,
    // A local adapter's output type becomes known when its next call is lowered.
    zip_reverse: bool = false,
    handle_ty: TypeId = typeck.TY_ERROR,
    peek_slot: ?Val = null,
    set_op: ?struct { other: Val, combine: bool } = null,
    item_hint: TypeId = typeck.TY_ERROR,
    source: Val,
    next_fn: ?ItemId = null,
    index: VarId,
    end: VarId,
    cycle: bool = false,
    cycle_start: ValueId = NONE,
    reverse: bool = false,
    borrow: bool = false,
    mutable: bool = false,
    projection: enum { pairs, keys, values } = .pairs,
    builtin: union(enum) {
        none,
        chars,
        char_indices,
        peekable,
        local_peek,
        repeat,
        repeat_with: IterCallable,
        from_fn: IterCallable,
        directory,
        dyn_iter: TypeId,
        argv,
        causes,
        path_ancestors,
        chain: ValueId,
        buf_lines: struct { ptr: ValueId, kind: u64 },
    } = .none,
    last: ?usize = null,
    mode: IterMode = .elements,
    flat_map: ?struct { mapper: ?IterCallable, data: VarId } = null,
};

pub const Adapter = struct {
    previous: ?usize,
    op: union(enum) { step: struct { width: ValueId, skip: VarId, reverse: bool }, zip: IterSpec, map: IterCallable, filter: IterCallable, take_while: IterCallable, skip_while: struct { pred: IterCallable, active: VarId }, filter_map: IterCallable, skip: VarId, take: VarId, copy: bool, enumerate: struct { counter: VarId, reverse: bool } },
};

pub const Consumer = union(enum) {
    command_args: Val,
    extend: Val,
    min,
    max,
    min_by_key: NodeIndex,
    max_by_key: NodeIndex,
    fold: struct { init: ?NodeIndex, callable: NodeIndex, fallible: bool },
    next,
    nth: NodeIndex,
    last,
    count,
    sum,
    product,
    any: NodeIndex,
    all: NodeIndex,
    find: NodeIndex,
    for_each: NodeIndex,
    position: NodeIndex,
    rposition: NodeIndex,
    collect,
    body: struct { pat: NodeIndex, block: NodeIndex },
};

pub fn iteratorCounter(self: *FnLowerer) !VarId {
    const id = self.allocVarId();
    try self.b.writeVar(id, self.b.current_block, try self.b.constU64(0));
    return id;
}

// Keep the remaining slice in the Vec prefix and preserve the allocation base.
pub fn vecIntoIter(self: *FnLowerer, vec: Val, elem: TypeId) !Val {
    const slot = try self.emitEntryAlloca(32, 8);
    try self.emitCopyBytes(slot, vec.val, 24);
    try self.b.store64(slot, try self.b.load64(vec.val, 0), 24);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internVecIter(self.gpa, elem), .val = slot };
}

pub fn isArgs(self: *FnLowerer, ty: TypeId) bool {
    return self.out.args_iter_ty == ty or self.out.args_os_iter_ty == ty;
}

pub fn argsItem(self: *FnLowerer, ty: TypeId) !TypeId {
    return if (self.out.args_os_iter_ty == ty)
        try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "OsString"))
    else
        try self.tctx.internString(self.gpa);
}

pub fn argsNext(self: *FnLowerer, recv: Val) !Val {
    const elem = try self.argsItem(self.tctx.derefAll(recv.ty));
    const slot = try self.emitEntryAlloca(32, 8);
    _ = try self.b.call(try self.helper(.args_next), .void, &.{ slot, recv.val });
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internOption(self.gpa, elem), .val = slot };
}

pub const StoredIterator = enum { chars, char_indices, peekable };

pub fn storedIterator(self: *FnLowerer, ty: TypeId) ?StoredIterator {
    const sym = self.tctx.structNameSym(ty) orelse return null;
    const repr = self.ws.interner.get(sym);
    if (std.mem.eql(u8, repr, "$std::str::Chars")) return .chars;
    if (std.mem.eql(u8, repr, "$std::str::CharIndices")) return .char_indices;
    if (std.mem.eql(u8, repr, "$std::iter::Peekable")) return .peekable;
    return null;
}

pub fn charsAsStr(self: *FnLowerer, recv: Val) anyerror!Val {
    const b = &self.b;
    const pos = try b.load64(recv.val, 16);
    return .{
        .kind = .slice,
        .ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false),
        .val = try b.gep(try b.load64(recv.val, 0), pos, 1),
        .len = try b.sub(try b.load64(recv.val, 8), pos),
    };
}

pub fn charsNext(self: *FnLowerer, recv: Val, reverse: bool, with_index: bool) anyerror!Val {
    const b = &self.b;
    const item_ty = if (with_index)
        try self.tctx.internTuple(self.gpa, &.{ typeck.TY_USIZE, typeck.TY_CHAR })
    else
        typeck.TY_CHAR;
    const result = try self.emitOptionNone(try self.tctx.internOption(self.gpa, item_ty));
    const pos = try b.load64(recv.val, 16);
    const decode = try b.createBlock();
    const done = try b.createBlock();
    const end = try b.load64(recv.val, 8);
    try b.branch(try b.cmp(.cmp_ult, pos, end), decode, done);
    b.switchToBlock(decode);
    try b.sealBlock(decode);
    const ptr = try b.load64(recv.val, 0);
    var start = pos;
    if (reverse) {
        start = try b.sub(end, try b.constU64(1));
        // A UTF-8 scalar has at most three trailing continuation bytes.
        for (0..3) |_| {
            const byte = try b.load8(try b.gep(ptr, start, 1), 0);
            const continuation = try b.cmp(.cmp_eq, try b.bitAnd(byte, try b.constU64(0xc0)), try b.constU64(0x80));
            start = try b.sub(start, continuation);
        }
        try b.store64(recv.val, start, 8);
    }
    const scalar = try self.readScalarAt(try b.gep(ptr, start, 1));
    if (!reverse) try b.store64(recv.val, try b.add(pos, scalar.width), 16);
    try b.store64(result.val, try b.constU64(1), 0);
    if (with_index) {
        const pair = try self.tuplePair(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = start }, scalar.ch);
        try self.emitStoreTyped(result.val, 8, item_ty, pair);
    } else {
        try self.emitStoreTyped(result.val, 8, typeck.TY_CHAR, scalar.ch);
    }
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}

pub fn iteratorNextMethod(self: *FnLowerer, ty: TypeId) ?ItemId {
    const owner = self.tctx.structNameSym(ty) orelse return null;
    const trait = self.ws.interner.lookup("Iterator") orelse return null;
    const next = self.ws.interner.lookup("next") orelse return null;
    return self.lookupTraitMethod(ty, owner, trait, next);
}

pub fn iteratorSource(self: *FnLowerer, recv: Val, borrow: bool) !?IterSpec {
    const ty = self.tctx.derefAll(recv.ty);
    if (ty >= self.tctx.types.len) return null;
    if (recoverIterator(self, ty)) |local| return local;
    if (self.tctx.dynIteratorItem(self.ws, recv.ty)) |item| return .{ .source = recv, .builtin = .{ .dyn_iter = item }, .index = try self.iteratorCounter(), .end = try self.iteratorCounter() };
    var source = recv;
    var full_span: ?VarId = null;
    var unbounded = false;
    if (self.isArgs(ty)) return .{ .source = recv, .builtin = .argv, .index = try self.iteratorCounter(), .end = try self.iteratorCounter() };
    var next_fn: ?ItemId = null;
    if (recv.kind != .slice) {
        switch (self.tctx.types.items(.tag)[ty]) {
            .read_dir_ty => return .{ .source = recv, .builtin = .directory, .index = try self.iteratorCounter(), .end = try self.iteratorCounter() },
            .range_ty => range: {
                const shape = self.tctx.rangeKind(ty);
                if (!shape.hasStart()) return null;
                const elem = self.tctx.types.items(.a)[ty];
                if (!shape.hasEnd()) {
                    unbounded = true;
                    if (!self.tctx.isInt128(elem)) source.val = try self.b.load64(recv.val, 0);
                    source.len = try self.b.constU64(std.math.maxInt(u64));
                    break :range;
                }
                if (elem == typeck.TY_U128 or elem == typeck.TY_I128) {
                    const lo = try self.emitLoadTyped(recv.val, 0, elem);
                    const hi = try self.emitLoadTyped(recv.val, 16, elem);
                    const ordered = (try self.wideBinary(.lt_eq, lo, hi)).val;
                    const distance = try self.wideBinary(.minus, hi, lo);
                    const length = if (shape.isInclusive()) try self.wideBinary(.plus, distance, try self.const128(elem, 1)) else distance;
                    // The iteration cursor measures a machine-word offset from the full base.
                    const zero = try self.b.constU64(0);
                    const fits = try self.b.cmp(.cmp_eq, length.len, zero);
                    const valid = if (shape.isInclusive()) try self.b.bitAnd(fits, try self.b.cmp(.cmp_ne, length.val, zero)) else fits;
                    try self.emitBoundsCheck(try self.b.bitOr(valid, try self.b.cmp(.cmp_eq, ordered, zero)));
                    source.len = try self.b.select(.u64, ordered, length.val, zero);
                    break :range;
                }
                const lo = try self.b.load64(recv.val, 0);
                const hi = try self.b.load64(recv.val, 8);
                const signed = self.tctx.isSigned(self.tctx.types.items(.a)[ty]);
                const ordered = try self.b.cmp(if (signed) .cmp_le else .cmp_ule, lo, hi);
                const distance = try self.b.sub(hi, lo);
                const length = if (shape.isInclusive()) try self.b.add(distance, try self.b.constU64(1)) else distance;
                if (shape.isInclusive()) {
                    full_span = self.allocVarId();
                    const wrapped = try self.b.cmp(.cmp_eq, length, try self.b.constU64(0));
                    try self.b.writeVar(full_span.?, self.b.current_block, try self.b.bitAnd(ordered, wrapped));
                }
                source.val = lo;
                source.len = try self.b.select(.u64, ordered, length, try self.b.constU64(0));
            },
            .option_ty => {
                // The discriminant is the length of the zero-or-one payload sequence.
                source.len = try self.b.load64(recv.val, 0);
                source.val = try self.b.gep(recv.val, try self.b.constU64(8), 1);
            },
            .array => source.len = try self.b.constU64(self.tctx.types.items(.b)[ty]),
            .vec_ty, .map_ty, .set_ty => {
                source.len = try self.b.load64(recv.val, 8);
                // Keep the ring header for logical indexing in either direction.
                if (!self.isDeque(ty)) source.val = try self.b.load64(recv.val, 0);
            },
            .struct_ty, .enum_ty => {
                if (borrow) return null;
                if (self.storedIterator(ty)) |kind| return .{
                    .source = .{ .kind = .agg_ptr, .ty = ty, .val = recv.val },
                    .builtin = switch (kind) {
                        .chars => .chars,
                        .char_indices => .char_indices,
                        .peekable => .peekable,
                    },
                    .index = try self.iteratorCounter(),
                    .end = try self.iteratorCounter(),
                };
                next_fn = self.iteratorNextMethod(ty) orelse blk: {
                    const owner = self.tctx.structNameSym(ty) orelse return null;
                    const next = self.ws.interner.lookup("next") orelse return null;
                    break :blk self.lookupReceiverMethod(ty, owner, next) orelse return null;
                };
                // Keep borrowed receivers intact. An owned scalar enum needs
                // one address for the entire loop, not a fresh copy per poll.
                if (recv.ty == ty and recv.kind == .scalar) {
                    const layout = self.tctx.layoutOf(ty);
                    const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
                    try self.emitStoreTyped(slot, 0, ty, recv);
                    source = .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, ty, true), .val = slot };
                }
            },
            else => return null,
        }
    }
    const end = self.allocVarId();
    if (next_fn == null) try self.b.writeVar(end, self.b.current_block, source.len);
    const owned_cursor = self.tctx.types.items(.tag)[recv.ty] == .box_ty and
        self.tctx.types.items(.tag)[ty] == .vec_ty and self.tctx.types.items(.b)[ty] == 1;
    return .{
        .source = source,
        .full_span = full_span,
        .unbounded = unbounded,
        .end = end,
        .index = try self.iteratorCounter(),
        .next_fn = next_fn,
        .borrow = borrow or (ty != recv.ty and !owned_cursor) or recv.kind == .slice,
        // IntoIterator preserves &mut, while .iter() takes a shared reborrow.
        .mutable = !borrow and self.tctx.types.items(.tag)[recv.ty] == .ref_mut,
    };
}

pub fn pollIterator(self: *FnLowerer, spec: IterSpec) anyerror!Val {
    const sequence = spec.source;
    return switch (spec.builtin) {
        .dyn_iter => |item| blk: {
            const result = try self.emitOptionNone(try self.tctx.internOption(self.gpa, item));
            const shift = try self.b.constU64(32);
            const delta = try self.b.asr(try self.b.shl(try self.b.load32(sequence.len, 0), shift), shift);
            const addr = try self.b.gep(sequence.len, delta, 1);
            _ = try self.b.callIndirect(addr, .void, &.{ result.val, sequence.val });
            break :blk result;
        },
        .repeat, .repeat_with, .from_fn, .path_ancestors => unreachable,
        .chars => try self.charsNext(sequence, spec.reverse, false),
        .char_indices => try self.charsNext(sequence, spec.reverse, true),
        .peekable, .local_peek => try self.peekOperation(spec, "next", &.{}),
        .directory => try self.readDirNext(sequence),
        .argv => try self.argsNext(sequence),
        .causes => try self.nextCause(spec),
        .chain => |rhs| try self.chainNext(spec, rhs),
        .buf_lines => |reader| try self.bufLinesNext(reader.ptr, reader.kind),
        .none => blk: {
            const ty = self.tctx.derefAll(sequence.ty);
            const method = if (spec.reverse)
                self.lookupTraitMethod(ty, self.tctx.structNameSym(ty) orelse return error.UnsupportedConstruct, self.ws.interner.lookup("DoubleEndedIterator") orelse return error.UnsupportedConstruct, self.ws.interner.lookup("next_back") orelse return error.UnsupportedConstruct)
            else
                spec.next_fn;
            break :blk try self.emitGenericItemCall(method orelse return error.UnsupportedConstruct, ty, sequence, &.{}, null, typeck.TY_ERROR);
        },
    };
}

pub fn peekOperation(self: *FnLowerer, spec: IterSpec, name: []const u8, args: []const NodeIndex) anyerror!Val {
    const b = &self.b;
    const local = spec.builtin == .local_peek;
    const cursor = spec.source;
    const expected = if (std.mem.eql(u8, name, "next_if_eq")) try self.lowerExpr(args[0]) else null;
    const flag = if (local) 0 else (self.tctx.lookupStructFieldByIndex(cursor.ty, 1) orelse return error.UnsupportedConstruct).offset;
    const stored = if (local) null else blk: {
        const field = self.tctx.lookupStructFieldByIndex(cursor.ty, 2) orelse return error.UnsupportedConstruct;
        break :blk try self.emitLoadTyped(cursor.val, field.offset, field.ty);
    };
    const full = if (local) try b.readVar(spec.index, b.current_block) else try b.load64(cursor.val, flag);
    const fill = try b.createBlock();
    const ready = try b.createBlock();
    try b.branch(full, ready, fill);
    b.switchToBlock(fill);
    try b.sealBlock(fill);
    const next = if (local) blk: {
        const inner = self.iterators.get(cursor.val) orelse return error.UnsupportedConstruct;
        break :blk try self.consumeIterator(inner, .next, typeck.TY_ERROR);
    } else blk: {
        const field = self.tctx.lookupStructFieldByIndex(cursor.ty, 0) orelse return error.UnsupportedConstruct;
        const value = try self.emitLoadTyped(cursor.val, field.offset, field.ty);
        const inner = try self.forIterator(value);
        if (self.tctx.types.items(.tag)[self.tctx.derefAll(value.ty)] != .range_ty)
            break :blk try self.pollIterator(inner);
        // Range's lower bound is its persistent cursor. Advance only for Some.
        const opt = try self.consumeIterator(inner, .next, typeck.TY_ERROR);
        try b.store64(value.val, try b.add(inner.source.val, try b.load64(opt.val, 0)), 0);
        break :blk opt;
    };
    const cache = stored orelse blk: {
        const upstream = self.iterators.getPtr(cursor.val) orelse return error.UnsupportedConstruct;
        if (upstream.peek_slot == null) {
            const layout = self.tctx.layoutOf(next.ty);
            upstream.peek_slot = .{ .kind = .agg_ptr, .ty = next.ty, .val = try self.emitEntryAlloca(layout.size, layout.@"align") };
        }
        break :blk upstream.peek_slot.?;
    };
    if (cache.ty != next.ty) return error.UnsupportedConstruct;
    try self.emitStoreTyped(cache.val, 0, cache.ty, next);
    const one = try b.constU64(1);
    if (local) try b.writeVar(spec.index, b.current_block, one) else try b.store64(cursor.val, one, flag);
    try b.jump(ready);
    b.switchToBlock(ready);
    try b.sealBlock(ready);

    const present = try b.load64(cache.val, 0);
    const item = self.tctx.types.items(.a)[cache.ty];
    const mutable = std.mem.eql(u8, name, "peek_mut");
    const reference = Val{
        .kind = .scalar,
        .ty = try self.tctx.internRef(self.gpa, item, mutable),
        .val = try b.gep(cache.val, try b.constU64(8), 1),
    };
    if (mutable or std.mem.eql(u8, name, "peek")) {
        const result = try self.emitOptionSome(reference, typeck.TY_ERROR);
        try b.store64(result.val, present, 0);
        return result;
    }

    const result = try self.emitOptionNone(cache.ty);
    const done = try b.createBlock();
    if (args.len != 0) {
        const check = try b.createBlock();
        const take = try b.createBlock();
        try b.branch(present, check, take);
        b.switchToBlock(check);
        try b.sealBlock(check);
        const accept = if (expected) |value|
            try self.emitGenericEq(reference, value)
        else
            try self.toScalar(try self.invokeInlineCallable(args[0], reference, typeck.TY_BOOL));
        try b.branch(accept, take, done);
        b.switchToBlock(take);
        try b.sealBlock(take);
    }
    try self.emitStoreTyped(result.val, 0, cache.ty, cache);
    const zero = try b.constU64(0);
    // Invalidate the moved payload before a subsequent structural clone.
    try b.store64(cache.val, zero, 0);
    if (local) try b.writeVar(spec.index, b.current_block, zero) else try b.store64(cursor.val, zero, flag);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}

fn unitStride(self: *FnLowerer, spec: IterSpec) bool {
    if (spec.builtin != .none or spec.next_fn != null or spec.mode != .elements or spec.cycle or spec.flat_map != null) return false;
    var current = spec.last;
    while (current) |id| : (current = self.adapters.items[id].previous) switch (self.adapters.items[id].op) {
        .copy, .map => {},
        else => return false,
    };
    return true;
}

fn checkReverse(self: *FnLowerer, spec: IterSpec) !void {
    if (spec.cycle or spec.flat_map != null or (spec.mode != .elements and spec.mode != .chunks and spec.mode != .windows)) return error.UnsupportedConstruct;
    switch (spec.builtin) {
        .none, .chars, .char_indices, .chain => {},
        else => return error.UnsupportedConstruct,
    }
    var current = spec.last;
    while (current) |id| : (current = self.adapters.items[id].previous) switch (self.adapters.items[id].op) {
        .skip, .take, .take_while, .skip_while => return error.UnsupportedConstruct,
        else => {},
    };
}

fn iteratorToken(self: *FnLowerer, ty: TypeId) ?ValueId {
    if (self.tupleField(ty, 1) != null) return null;
    const field = self.tupleField(ty, 0) orelse return null;
    const token = self.tctx.derefType(field.ty);
    if (self.tctx.types.items(.tag)[token] != .array) return null;
    if (self.tctx.types.items(.tag)[field.ty] != .ptr_const or self.tctx.types.items(.a)[token] != typeck.TY_VOID) return null;
    return self.tctx.types.items(.b)[token];
}

fn recoverIterator(self: *FnLowerer, ty: TypeId) ?IterSpec {
    const local = self.iterators.get(iteratorToken(self, ty) orelse return null) orelse return null;
    return if (local.handle_ty == ty) local else null;
}

// An opaque iterator may carry SSA counters and adapter descriptors local to
// its producer. Lower the producer in the caller so that identity survives.
fn returnedIterator(self: *FnLowerer, recv: Val, ty: TypeId, name: []const u8) anyerror!?Val {
    const owner = self.tctx.structNameSym(ty) orelse return null;
    const sym = self.ws.interner.lookup(name) orelse return null;
    const method = self.lookupReceiverMethod(ty, owner, sym) orelse return null;
    const fi = self.res.items.items(.file_id)[method];
    const tree = &self.ws.files.items(.ast)[fi];
    const info = tree.fnInfo(self.res.items.items(.ast_node)[method]);
    if (info.body == parser.null_node or info.params.len != 1 or info.ret_ty == parser.null_node or
        tree.nodes.items(.tag)[info.ret_ty] != .ty_impl_trait or !self.takesReceiver(method)) return null;
    const bound = tree.nodes.items(.lhs)[info.ret_ty];
    if (bound == parser.null_node or tree.nodes.items(.tag)[bound] != .ty_path) return null;
    var token = tree.nodes.items(.lhs)[bound];
    while (token < tree.nodes.items(.rhs)[bound]) : (token += 1) {
        const part = resolve.tokText(self.ws.files.items(.src)[fi], &self.ws.files.items(.lexed)[fi], token);
        if (std.mem.eql(u8, part, "<")) return null;
        if (std.mem.eql(u8, part, "Iterator") or std.mem.eql(u8, part, "ExactSizeIterator")) break;
    } else return null;
    if (try self.forwardedIterator(recv, method)) |cursor| return try self.iteratorHandle(cursor);
    var spec = try root.resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, method, ty, @splat(typeck.TY_ERROR), @splat(0), true);
    var receiver = recv;
    if (spec.params[0].self_is_ref and recv.ty == ty) {
        if (recv.kind != .agg_ptr) return null;
        receiver = .{ .kind = .scalar, .ty = spec.params[0].ty, .val = recv.val };
    }
    spec.ret_ty = typeck.TY_ERROR;
    return try self.inlineIteratorCall(&spec, receiver, &.{});
}

fn rangeEndpointType(self: *FnLowerer, arg: NodeIndex) ?TypeId {
    const tree = self.ast();
    const tags = tree.nodes.items(.tag);
    const lhs = tree.nodes.items(.lhs);
    const toks = tree.nodes.items(.main_tok);
    // Method calls are emitted immediately after their final argument.
    const call = arg + 1;
    if (call >= tags.len or tags[call] != .expr_method_call) return null;
    const args = tree.methodCallArgs(call);
    if (args.len != 1 or args[0] != arg) return null;
    var range = lhs[call];
    while (tags[range] == .expr_paren) range = lhs[range];
    if (tags[range] != .expr_range) return null;
    const lo = lhs[range];
    const hi = tree.nodes.items(.rhs)[range];
    if (lo == parser.null_node or hi == parser.null_node or tags[lo] != .expr_literal or tags[hi] != .expr_literal) return null;
    if (root.intLiteralSuffix(self.tokSlice(toks[lo])) != null) return null;
    return root.intLiteralSuffix(self.tokSlice(toks[hi]));
}

pub fn iteratorMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex, hint: TypeId) anyerror!?Val {
    errdefer self.noteError("UnsupportedIterator", name, parser.null_node, "cannot lower iterator operation");
    const eql = std.mem.eql;
    const base_ty = self.tctx.derefAll(recv.ty);
    const previous = self.iterators.get(recv.val) orelse recoverIterator(self, base_ty);
    if (previous == null and args.len == 0 and base_ty < self.tctx.types.len) {
        if (try returnedIterator(self, recv, base_ty, name)) |result| return result;
    }
    if (args.len == 0 and eql(u8, name, "size_hint") and iteratorToken(self, base_ty) != null) {
        if (previous) |spec| {
            if (unitStride(self, spec) and spec.set_op == null) {
                const n = Val{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try remainingItems(self, spec) };
                return try self.tuplePair(n, try self.emitOptionSome(n, typeck.TY_ERROR));
            }
        }
        // Iterator's default bounds when the adapter has no known exact length.
        return try self.tuplePair(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(0) }, try self.emitOptionNone(try self.tctx.internOption(self.gpa, typeck.TY_USIZE)));
    }

    if (previous) |spec| {
        if (args.len == 0 and spec.mode == .chunks and spec.mode.chunks.exact and
            (eql(u8, name, "remainder") or eql(u8, name, "into_remainder")))
        {
            const mutable = eql(u8, name, "into_remainder");
            if (mutable and !spec.mutable) return error.UnsupportedConstruct;
            const src = spec.source;
            const elem = self.tctx.sliceElemType(src.ty) orelse self.tctx.types.items(.a)[self.tctx.derefAll(src.ty)];
            const n = try self.b.urem(src.len, spec.mode.chunks.width);
            const ptr = try self.b.gep(src.val, try self.b.sub(src.len, n), @max(1, self.tctx.layoutOf(elem).size));
            return Val{ .kind = .slice, .ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), mutable), .val = ptr, .len = n };
        }
    }
    if (args.len == 0 and eql(u8, name, "len")) {
        if (previous) |spec| {
            if (spec.builtin == .none and spec.next_fn == null and spec.last == null and
                (spec.mode == .elements or spec.mode == .chunks or spec.mode == .windows) and !spec.cycle and spec.flat_map == null and spec.set_op == null)
            {
                return Val{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try remainingItems(self, spec) };
            }
        } else if (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .range_ty) {
            const range = (try self.iteratorSource(recv, false)) orelse return null;
            return Val{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = range.source.len };
        }
    }
    // Option implements IntoIterator, but map, take and zip are inherent methods.
    if (previous == null and base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .option_ty and
        !eql(u8, name, "iter") and !eql(u8, name, "iter_mut") and !eql(u8, name, "into_iter")) return null;
    const stored = self.storedIterator(base_ty);
    const chars = stored == .chars or stored == .char_indices;
    const peekable = stored == .peekable;
    if ((stored != null or previous != null) and args.len == 0 and eql(u8, name, "by_ref"))
        return Val{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, base_ty, true), .val = recv.val };
    if (chars and args.len == 0) {
        if (eql(u8, name, "as_str")) return try self.charsAsStr(recv);
        if (stored == .char_indices and eql(u8, name, "offset"))
            return Val{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(recv.val, 16) };
        if (eql(u8, name, "next") or eql(u8, name, "next_back"))
            return try self.charsNext(recv, eql(u8, name, "next_back"), stored == .char_indices);
    }
    if (args.len == 0 and eql(u8, name, "peekable")) {
        const inner = previous orelse (try self.iteratorSource(recv, false)) orelse return null;
        const range = self.tctx.types.items(.tag)[base_ty] == .range_ty and self.tctx.rangeKind(base_ty) == .exclusive;
        if (previous != null or (stored == null and !range and inner.next_fn == null)) {
            return try self.iteratorHandle(.{
                .source = try self.iteratorHandle(inner),
                .builtin = .local_peek,
                .index = try self.iteratorCounter(),
                .end = try self.iteratorCounter(),
            });
        }
        const item = try typeck.iteratorItem(self.gpa, self.ws, self.res, self.tctx, base_ty);
        if (item == typeck.TY_ERROR) return error.UnsupportedConstruct;
        const ty = try self.tctx.internPeekable(self.gpa, self.ws, recv.ty, item);
        const layout = self.tctx.layoutOf(ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        try self.emitStoreTyped(slot, 0, recv.ty, recv);
        const zero = try self.b.constU64(0);
        try self.b.store64(slot, zero, (self.tctx.lookupStructFieldByIndex(ty, 1) orelse return error.UnsupportedConstruct).offset);
        try self.b.store64(slot, zero, (self.tctx.lookupStructFieldByIndex(ty, 2) orelse return error.UnsupportedConstruct).offset);
        return Val{ .kind = .agg_ptr, .ty = ty, .val = slot };
    }
    if (peekable or (previous != null and previous.?.builtin == .local_peek and previous.?.last == null)) {
        if ((args.len == 0 and (eql(u8, name, "peek") or eql(u8, name, "peek_mut") or eql(u8, name, "next"))) or
            (args.len == 1 and (eql(u8, name, "next_if") or eql(u8, name, "next_if_eq"))))
            return try self.peekOperation(previous orelse try self.forIterator(recv), name, args);
    }
    if (args.len == 0 and previous == null and base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .range_ty and
        self.tctx.rangeKind(base_ty).isInclusive() and self.tctx.rangeKind(base_ty).hasStart() and (eql(u8, name, "next") or eql(u8, name, "next_back")))
    {
        const elem = self.tctx.types.items(.a)[base_ty];
        if (!self.tctx.isInt128(elem)) {
            const b = &self.b;
            const ptr = (try self.loadThroughRefs(recv)).val;
            const lo = try b.load64(ptr, 0);
            const hi = try b.load64(ptr, 8);
            const back = eql(u8, name, "next_back");
            const valid = try b.cmp(if (self.tctx.isSigned(elem)) .cmp_le else .cmp_ule, lo, hi);
            const more = try b.cmp(if (self.tctx.isSigned(elem)) .cmp_lt else .cmp_ult, lo, hi);
            const one = try b.constU64(1);
            // Encode exhaustion as 1..=0 even when advancing MAX would wrap.
            try b.store64(ptr, try b.select(.u64, more, if (back) lo else try b.add(lo, one), one), 0);
            try b.store64(ptr, try b.select(.u64, more, if (back) try b.sub(hi, one) else hi, try b.constU64(0)), 8);
            return try self.scalarOption(elem, if (back) hi else lo, valid);
        }
    }
    const comparison = if (args.len == 1) std.meta.stringToEnum(IterCmp, name) else null;
    if (comparison) |op| {
        const range = base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .range_ty;
        const cursor = base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .vec_ty and self.tctx.types.items(.b)[base_ty] == 1;
        if (previous != null or range or cursor or chars or peekable or self.iteratorNextMethod(base_ty) != null) {
            const lhs = previous orelse try self.forIterator(recv);
            const input = try self.lowerExpr(args[0]);
            if (self.recovering and input.ty == typeck.TY_ERROR) return try self.poisonVal();
            const rhs = try self.forIterator(input);
            return try self.compareIterators(lhs, rhs, op);
        }
    }
    if (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .vec_ty and !self.isDeque(base_ty)) {
        const cursor = self.tctx.types.items(.b)[base_ty] == 1;
        const elem = self.tctx.types.items(.a)[base_ty];
        if (args.len == 0 and eql(u8, name, "into_iter") and recv.ty == base_ty) {
            if (cursor) return recv;
            return try self.vecIntoIter(recv, elem);
        }
        if (!cursor and args.len == 1 and eql(u8, name, "truncate")) {
            const n = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
            const len = try self.b.load64(recv.val, 8);
            try self.truncateVec(recv, elem, len, try self.b.select(.u64, try self.b.cmp(.cmp_ult, n, len), n, len));
            return Val{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (cursor and args.len == 0 and (eql(u8, name, "len") or eql(u8, name, "size_hint"))) {
            const len = Val{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(recv.val, 8) };
            if (eql(u8, name, "len")) return len;
            return try self.tuplePair(len, try self.emitOptionSome(len, typeck.TY_ERROR));
        }
        if (cursor and ((args.len == 0 and eql(u8, name, "next")) or (args.len == 1 and eql(u8, name, "nth")))) {
            const zero = try self.b.constU64(0);
            const n = if (args.len == 0) zero else try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
            var spec = (try self.iteratorSource(recv, false)).?;
            spec.borrow = false;
            const len = spec.source.len;
            const valid = try self.b.cmp(.cmp_ult, n, len);
            const consumed = try self.b.select(.u64, valid, try self.b.add(n, try self.b.constU64(1)), len);
            const stride = @max(1, self.tctx.layoutOf(elem).size);
            try self.b.store64(recv.val, try self.b.gep(spec.source.val, consumed, stride), 0);
            try self.b.store64(recv.val, try self.b.sub(len, consumed), 8);
            try self.b.writeVar(spec.index, self.b.current_block, n);
            return try self.consumeIterator(spec, .next, hint);
        }
        if (cursor and args.len == 0 and eql(u8, name, "next_back")) {
            var spec = (try self.iteratorSource(recv, false)).?;
            spec.borrow = false;
            spec.reverse = true;
            const len = spec.source.len;
            const non_empty = try self.b.cmp(.cmp_ne, len, try self.b.constU64(0));
            const next_len = try self.b.select(.u64, non_empty, try self.b.sub(len, try self.b.constU64(1)), len);
            try self.b.store64(recv.val, next_len, 8);
            return try self.consumeIterator(spec, .next, hint);
        }
    }
    if (args.len == 0 and eql(u8, name, "split_whitespace")) {
        const ty = self.tctx.derefAll(recv.ty);
        const str_ref = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
        const view: Val = if (ty == typeck.TY_STR and recv.kind == .slice)
            .{ .kind = .slice, .ty = str_ref, .val = recv.val, .len = recv.len }
        else if (self.tctx.types.items(.tag)[ty] == .string_ty)
            .{ .kind = .slice, .ty = str_ref, .val = try self.b.load64(recv.val, 0), .len = try self.b.load64(recv.val, 8) }
        else
            return null;
        var words = (try self.iteratorSource(view, true)) orelse return error.UnsupportedConstruct;
        words.mode = .whitespace;
        return try self.iteratorHandle(words);
    }
    if (args.len == 0 and eql(u8, name, "next_back")) {
        if (previous) |prior| {
            try checkReverse(self, prior);
            var backwards = prior;
            backwards.reverse = !prior.reverse;
            return try self.consumeIterator(backwards, .next, hint);
        }
    }
    const keys = eql(u8, name, "keys");
    const values_mut = eql(u8, name, "values_mut");
    const values = values_mut or eql(u8, name, "values");
    const into_values = eql(u8, name, "into_values");
    if ((keys or values or into_values) and self.tctx.types.items(.tag)[self.tctx.derefAll(recv.ty)] != .map_ty) return null;
    const borrowed = keys or values or eql(u8, name, "iter") or eql(u8, name, "iter_mut");
    const start = borrowed or into_values or eql(u8, name, "into_iter");
    const cycle = eql(u8, name, "cycle") and args.len == 0;
    const zip = eql(u8, name, "zip") and args.len == 1;
    const is_chain = eql(u8, name, "chain") and args.len == 1;
    const partial_chunks = eql(u8, name, "chunks") or eql(u8, name, "chunks_mut");
    const is_chunks = (partial_chunks or eql(u8, name, "chunks_exact") or eql(u8, name, "chunks_exact_mut")) and args.len == 1;
    const is_windows = eql(u8, name, "windows") and args.len == 1;
    const is_text = base_ty == typeck.TY_STR or (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .string_ty);
    if (is_text and args.len == 0 and eql(u8, name, "bytes")) {
        var bytes = try self.coerceToByteSlice(recv);
        bytes.ty = try self.tctx.internSlice(self.gpa, typeck.TY_U8);
        var spec = (try self.iteratorSource(bytes, false)) orelse return error.UnsupportedConstruct;
        spec.borrow = false;
        return try self.iteratorHandle(spec);
    }
    const is_lines = is_text and args.len == 0 and eql(u8, name, "lines");
    const inclusive = is_text and args.len == 1 and eql(u8, name, "split_inclusive");
    const terminator = is_text and args.len == 1 and eql(u8, name, "split_terminator");
    const is_match_indices = is_text and args.len == 1 and eql(u8, name, "match_indices");
    const is_matches = is_text and args.len == 1 and eql(u8, name, "matches");
    const is_split = is_matches or is_lines or inclusive or terminator or is_match_indices or (eql(u8, name, "split") and args.len == 1);
    if (previous == null and is_text and !is_split) return null;
    const is_flat_map = eql(u8, name, "flat_map") and args.len == 1;
    const flatten = eql(u8, name, "flatten") and args.len == 0 and (previous != null or self.tctx.types.items(.tag)[base_ty] == .vec_ty);
    const fallible = eql(u8, name, "try_fold");
    // Plain collections retain their inherent last() returning a reference.
    const iterator_receiver = previous != null or (recv.kind != .slice and base_ty < self.tctx.types.len and switch (self.tctx.types.items(.tag)[base_ty]) {
        .vec_ty => self.tctx.types.items(.b)[base_ty] == 1,
        .array, .map_ty, .set_ty => false,
        else => true,
    });
    const consumer: ?Consumer = if (args.len == 2 and (fallible or eql(u8, name, "fold")))
        .{ .fold = .{ .init = args[0], .callable = args[1], .fallible = fallible } }
    else if (args.len == 1 and iterator_receiver and eql(u8, name, "try_for_each"))
        .{ .fold = .{ .init = null, .callable = args[0], .fallible = true } }
    else if (args.len == 1 and iterator_receiver and eql(u8, name, "nth") and (previous != null or !self.isArgs(base_ty)))
        .{ .nth = args[0] }
    else if (args.len == 1 and eql(u8, name, "any"))
        .{ .any = args[0] }
    else if (args.len == 1 and eql(u8, name, "all"))
        .{ .all = args[0] }
    else if (args.len == 1 and eql(u8, name, "min_by_key"))
        .{ .min_by_key = args[0] }
    else if (args.len == 1 and eql(u8, name, "max_by_key"))
        .{ .max_by_key = args[0] }
    else if (args.len == 1 and eql(u8, name, "find"))
        .{ .find = args[0] }
    else if (args.len == 1 and eql(u8, name, "for_each"))
        .{ .for_each = args[0] }
    else if (args.len == 1 and eql(u8, name, "position"))
        .{ .position = args[0] }
    else if (args.len == 1 and eql(u8, name, "rposition"))
        .{ .rposition = args[0] }
    else if (args.len != 0)
        null
    else if (eql(u8, name, "count"))
        .count
    else if (eql(u8, name, "sum"))
        .sum
    else if (eql(u8, name, "product"))
        .product
    else if (eql(u8, name, "min"))
        .min
    else if (eql(u8, name, "max"))
        .max
    else if (eql(u8, name, "collect"))
        .collect
    else if (iterator_receiver and eql(u8, name, "last"))
        .last
    else if ((previous != null or self.tctx.dynIteratorItem(self.ws, recv.ty) != null) and eql(u8, name, "next"))
        .next
    else
        null;
    const enumerate = eql(u8, name, "enumerate");
    const step = args.len == 1 and eql(u8, name, "step_by");
    const reverse = eql(u8, name, "rev");
    const copy = eql(u8, name, "copied") or eql(u8, name, "cloned");
    const map = eql(u8, name, "map");
    const filter = eql(u8, name, "filter");
    const find_map = args.len == 1 and eql(u8, name, "find_map");
    const filter_map = find_map or (args.len == 1 and eql(u8, name, "filter_map"));
    const take = args.len == 1 and eql(u8, name, "take");
    const skip = args.len == 1 and eql(u8, name, "skip");
    const take_while = args.len == 1 and eql(u8, name, "take_while");
    const skip_while = args.len == 1 and eql(u8, name, "skip_while");
    // Keep argv's concrete cursor for constant-time skips and forwarding.
    if (previous == null and self.isArgs(base_ty) and (skip or eql(u8, name, "count"))) return null;
    if (!step and !is_chain and !cycle and !zip and !start and !is_chunks and !is_windows and !is_split and !flatten and !is_flat_map and consumer == null and !enumerate and !reverse and !copy and !map and !filter and !filter_map and !take and !skip and !take_while and !skip_while) return null;
    var source = recv;
    // An untyped lower bound defaults to u64 before the upper bound is
    // visited. Recover the explicit endpoint type before building the cursor.
    if (is_flat_map and previous == null and self.tctx.types.items(.tag)[base_ty] == .range_ty and
        self.tctx.types.items(.a)[base_ty] == typeck.TY_U64)
    {
        if (rangeEndpointType(self, args[0])) |elem|
            source.ty = try self.tctx.internRangeKind(self.gpa, elem, self.tctx.rangeKind(base_ty));
    }
    if (is_split and self.tctx.types.items(.tag)[self.tctx.derefAll(recv.ty)] == .string_ty) {
        source = try self.coerceToByteSlice(recv);
        source.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
    }
    var spec = previous orelse (try self.iteratorSource(source, borrowed or is_chunks or is_windows or is_split)) orelse return null;
    if (consumer) |c| {
        // Local adapters retain their SSA counters. Write the consumed
        // prefix back to concrete cursors at the common fold exit.
        const resume_cursor = previous == null and c == .fold and c.fold.fallible and iterator_receiver;
        const vec_cursor = resume_cursor and self.tctx.types.items(.tag)[base_ty] == .vec_ty;
        const range_cursor = resume_cursor and self.tctx.types.items(.tag)[base_ty] == .range_ty;
        if (vec_cursor or range_cursor) spec.borrow = false;
        const result = try self.consumeIterator(spec, c, hint);
        if (vec_cursor or range_cursor) {
            const consumed = try self.b.readVar(spec.index, self.b.current_block);
            if (vec_cursor) {
                const stride = @max(1, self.tctx.layoutOf(self.tctx.types.items(.a)[base_ty]).size);
                try self.b.store64(recv.val, try self.b.gep(spec.source.val, consumed, stride), 0);
                try self.b.store64(recv.val, try self.b.sub(spec.source.len, consumed), 8);
            } else {
                try self.b.store64(recv.val, try self.b.add(spec.source.val, consumed), 0);
            }
        }
        return result;
    }
    if (spec.set_op != null) return error.UnsupportedConstruct;
    if (keys) spec.projection = .keys;
    if (values or into_values) spec.projection = .values;
    if (values_mut or eql(u8, name, "iter_mut") or eql(u8, name, "chunks_exact_mut") or eql(u8, name, "chunks_mut")) spec.mutable = true;
    if (cycle) {
        // Cycle needs a replayable interval. Decode only the remaining suffix.
        if (spec.builtin == .chars and spec.last == null) {
            const rest = try self.charsAsStr(spec.source);
            const out = try self.emitEntryAlloca(24, 8);
            _ = try self.b.call(try self.helper(.chars), .void, &.{ out, rest.val, rest.len });
            const vec = Val{ .kind = .agg_ptr, .ty = try self.tctx.internVec(self.gpa, typeck.TY_CHAR), .val = out };
            const backwards = spec.reverse;
            spec = (try self.iteratorSource(vec, false)) orelse return error.UnsupportedConstruct;
            spec.reverse = backwards;
        }
        if (spec.mode != .elements or spec.builtin != .none or spec.next_fn != null or spec.flat_map != null or spec.mutable) return error.UnsupportedConstruct;
        var stage_id = spec.last;
        while (stage_id) |id| {
            const stage = self.adapters.items[id];
            if (stage.op != .copy) return error.UnsupportedConstruct;
            stage_id = stage.previous;
        }
        // Snapshot the remaining interval after any direct skip, take or next.
        if (!spec.cycle) {
            spec.cycle_start = try self.b.readVar(if (spec.reverse) spec.end else spec.index, self.b.current_block);
            spec.cycle = true;
        }
    } else if (is_chain) {
        // Range literals need their element hint before their endpoints are lowered.
        const input = if (self.ast().nodes.items(.tag)[args[0]] == .expr_range)
            try self.lowerExprWithHint(args[0], try chainRangeHint(self, spec))
        else
            try self.lowerExpr(args[0]);
        if (self.recovering and input.ty == typeck.TY_ERROR) return try self.poisonVal();
        const rhs = try self.forIterator(input);
        spec = .{
            .source = try self.iteratorHandle(spec),
            .builtin = .{ .chain = (try self.iteratorHandle(rhs)).val },
            .index = try self.iteratorCounter(),
            .end = try self.iteratorCounter(),
        };
    } else if (zip) {
        const other = try self.lowerExpr(args[0]);
        if (self.recovering and other.ty == typeck.TY_ERROR) return try self.poisonVal();
        var rhs = self.iterators.get(other.val) orelse (try self.iteratorSource(other, false)) orelse return error.UnsupportedConstruct;
        rhs.zip_reverse = spec.reverse;
        if (unitStride(self, spec) and unitStride(self, rhs) and !spec.unbounded and !rhs.unbounded and spec.full_span == null and rhs.full_span == null) {
            const a = try remainingItems(self, spec);
            const b = try remainingItems(self, rhs);
            const n = try self.b.select(.u64, try self.b.cmp(.cmp_ult, a, b), a, b);
            for ([_]IterSpec{ spec, rhs }) |side| {
                const lo = try self.b.readVar(side.index, self.b.current_block);
                const hi = try self.b.readVar(side.end, self.b.current_block);
                try self.b.writeVar(if (side.reverse) side.index else side.end, self.b.current_block, if (side.reverse) try self.b.sub(hi, n) else try self.b.add(lo, n));
            }
        }
        try self.adapters.append(self.gpa, .{ .previous = spec.last, .op = .{ .zip = rhs } });
        spec.last = self.adapters.items.len - 1;
    } else if (is_chunks or is_windows) {
        const width_arg = try self.lowerExprWithHint(args[0], typeck.TY_USIZE);
        if (self.recovering and width_arg.ty == typeck.TY_ERROR) return try self.poisonVal();
        const width = try self.toScalar(width_arg);
        try self.emitBoundsCheck(try self.b.cmp(.cmp_ne, width, try self.b.constU64(0)));
        if (is_windows) {
            const len = spec.source.len;
            const count = try self.b.add(try self.b.sub(len, width), try self.b.constU64(1));
            try self.b.writeVar(spec.end, self.b.current_block, try self.b.select(.u64, try self.b.cmp(.cmp_ule, width, len), count, try self.b.constU64(0)));
        } else if (!partial_chunks) {
            const len = spec.source.len;
            try self.b.writeVar(spec.end, self.b.current_block, try self.b.sub(len, try self.b.urem(len, width)));
        }
        spec.mode = if (is_windows) .{ .windows = width } else .{ .chunks = .{ .width = width, .exact = !partial_chunks } };
    } else if (is_split) {
        spec.mode = .{ .split = .{
            .pred = self.iterCallable(if (is_lines) parser.null_node else args[0]),
            .done = try self.iteratorCounter(),
            .kind = if (is_lines) .lines else if (is_matches) .matches else if (is_match_indices) .match_indices else if (inclusive) .inclusive else if (terminator) .terminator else .plain,
        } };

        if (is_lines) {
            spec.mode.split.delimiter = try self.b.constU64('\n');
        } else if (is_text and self.ast().nodes.items(.tag)[args[0]] != .expr_closure) {
            const pattern = try self.lowerExpr(args[0]);
            if (pattern.ty == typeck.TY_CHAR) {
                spec.mode.split.delimiter = try self.toScalar(pattern);
            } else if (self.tctx.derefAll(pattern.ty) == typeck.TY_STR) {
                spec.mode.split.pattern = pattern;
                spec.mode.split.started = try self.iteratorCounter();
            } else if (self.tctx.types.items(.tag)[pattern.ty] != .closure_ty) return error.UnsupportedConstruct;
        }
    } else if (step) {
        const width = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
        try self.emitBoundsCheck(try self.b.cmp(.cmp_ne, width, try self.b.constU64(0)));
        try self.adapters.append(self.gpa, .{ .previous = spec.last, .op = .{ .step = .{
            .width = width,
            .skip = try self.iteratorCounter(),
            .reverse = spec.reverse,
        } } });
        spec.last = self.adapters.items.len - 1;
    } else if (take or skip) {
        const n = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
        if (spec.cycle or spec.last != null or spec.mode != .elements or spec.builtin != .none or spec.next_fn != null or spec.flat_map != null) {
            const remaining = self.allocVarId();
            try self.b.writeVar(remaining, self.b.current_block, n);
            try self.adapters.append(self.gpa, .{ .previous = spec.last, .op = if (take) .{ .take = remaining } else .{ .skip = remaining } });
            spec.last = self.adapters.items.len - 1;
            return try self.iteratorHandle(spec);
        }
        const lo = try self.b.readVar(spec.index, self.b.current_block);
        const hi = try self.b.readVar(spec.end, self.b.current_block);
        const len = try self.b.sub(hi, lo);
        var fits = try self.b.cmp(.cmp_ult, n, len);
        if (spec.full_span) |id| {
            const full = try self.b.readVar(id, self.b.current_block);
            fits = try self.b.bitOr(fits, full);
            const zero = try self.b.constU64(0);
            try self.b.writeVar(id, self.b.current_block, if (take) zero else try self.b.bitAnd(full, try self.b.cmp(.cmp_eq, n, zero)));
        }
        const width = if (spec.unbounded) n else try self.b.select(.u64, fits, n, len);
        if (take) spec.unbounded = false;
        const limit = if (spec.reverse) try self.b.sub(hi, width) else try self.b.add(lo, width);
        try self.b.writeVar(if (take != spec.reverse) spec.end else spec.index, self.b.current_block, limit);
    } else if (is_flat_map or flatten) {
        // Keep a cursor over the current inner buffer across successive next calls.
        spec = .{
            .source = try self.iteratorHandle(spec),
            .index = try self.iteratorCounter(),
            .end = try self.iteratorCounter(),
            .flat_map = .{ .mapper = if (flatten) null else self.iterCallable(args[0]), .data = try self.iteratorCounter() },
        };
    } else if (reverse) {
        try checkReverse(self, spec);
        spec.reverse = !spec.reverse;
    } else if (!start) {
        const sw_var: VarId = if (skip_while) blk: {
            const v = self.allocVarId();
            try self.b.writeVar(v, self.b.current_block, try self.b.constU64(1));
            break :blk v;
        } else 0;
        try self.adapters.append(self.gpa, .{
            .previous = spec.last,
            .op = if (enumerate) .{ .enumerate = .{ .counter = try self.iteratorCounter(), .reverse = spec.reverse } } else if (copy) .{ .copy = eql(u8, name, "cloned") } else blk: {
                if (args.len != 1) return error.UnsupportedConstruct;
                const callback = self.iterCallable(args[0]);
                if (map) break :blk .{ .map = callback };
                if (filter_map) break :blk .{ .filter_map = callback };
                if (take_while) break :blk .{ .take_while = callback };
                if (skip_while) break :blk .{ .skip_while = .{ .pred = callback, .active = sw_var } };
                break :blk .{ .filter = callback };
            },
        });
        spec.last = self.adapters.items.len - 1;
    }
    if (find_map) return try self.consumeIterator(spec, .next, hint);
    // SSA counters are local to one function. A stored projection can be
    // advanced by a separate closure body, so give it a shared concrete
    // cursor. Only precompute pure views of an immutable contiguous source.
    if (map and args.len == 1 and previous != null and previous.?.last == null and spec.borrow and !spec.mutable and
        !spec.cycle and spec.mode == .elements and spec.builtin == .none and spec.next_fn == null and spec.flat_map == null and
        self.lock_binding != parser.null_node and self.lock_binding < self.ast().nodes.len and
        self.ast().nodes.items(.tag)[self.lock_binding] == .expr_method_call)
    {
        const tree = self.ast();
        const init_args = tree.methodCallArgs(self.lock_binding);
        if (init_args.len == 1 and init_args[0] == args[0] and tree.nodes.items(.tag)[args[0]] == .expr_path) {
            const path = self.collectPathSegments(tree.nodes.items(.lhs)[args[0]], tree.nodes.items(.rhs)[args[0]]);
            const elem = self.tctx.sliceElemType(spec.source.ty) orelse self.tctx.types.items(.a)[self.tctx.derefAll(spec.source.ty)];
            if (elem < self.tctx.types.len and self.tctx.types.items(.tag)[elem] == .string_ty and path.len >= 2 and
                eql(u8, self.tokSlice(path.toks[path.len - 2]), "String") and eql(u8, self.tokSlice(path.toks[path.len - 1]), "as_str"))
            {
                const views = try self.consumeIterator(spec, .collect, typeck.TY_ERROR);
                return try self.vecIntoIter(views, self.bufferElem(views.ty));
            }
        }
    }
    return try self.iteratorHandle(spec);
}

pub fn cloneCounter(self: *FnLowerer, original: VarId) !VarId {
    const copy = self.allocVarId();
    try self.b.writeVar(copy, self.b.current_block, try self.b.readVar(original, self.b.current_block));
    return copy;
}

// Share immutable inputs, but snapshot every cursor at the clone expression.
pub fn cloneIterator(self: *FnLowerer, original: IterSpec) anyerror!IterSpec {
    // These cursors live in the underlying resource, outside the descriptor.
    switch (original.builtin) {
        .dyn_iter, .directory, .argv, .buf_lines => return error.UnsupportedConstruct,
        .none, .chars, .char_indices, .peekable, .local_peek, .chain, .repeat, .repeat_with, .from_fn, .causes, .path_ancestors => {},
    }
    var spec = original;
    if (original.full_span) |id| spec.full_span = try self.cloneCounter(id);
    spec.index = try self.cloneCounter(original.index);
    if (original.next_fn != null or original.builtin == .chars or original.builtin == .char_indices or original.builtin == .peekable) {
        spec.source = try self.emitDeepClone(original.source, original.source.ty);
    } else {
        spec.end = try self.cloneCounter(original.end);
    }
    if (spec.mode == .split) {
        spec.mode.split.done = try self.cloneCounter(spec.mode.split.done);
        if (spec.mode.split.started) |started| spec.mode.split.started = try self.cloneCounter(started);
    }
    if (spec.flat_map) |*flat| flat.data = try self.cloneCounter(flat.data);
    if (spec.flat_map != null or spec.builtin == .chain or spec.builtin == .local_peek) {
        const upstream = self.iterators.get(spec.source.val) orelse return error.UnsupportedConstruct;
        var copy = try self.cloneIterator(upstream);
        if (upstream.peek_slot) |slot| {
            const active = try self.b.createBlock();
            const done = try self.b.createBlock();
            try self.b.branch(try self.b.readVar(spec.index, self.b.current_block), active, done);
            self.b.switchToBlock(active);
            try self.b.sealBlock(active);
            copy.peek_slot = try self.emitDeepClone(slot, slot.ty);
            try self.b.jump(done);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
        }
        spec.source = try self.iteratorHandle(copy);
    }
    if (spec.builtin == .chain) {
        const rhs = self.iterators.get(spec.builtin.chain) orelse return error.UnsupportedConstruct;
        spec.builtin.chain = (try self.iteratorHandle(try self.cloneIterator(rhs))).val;
    }
    spec.last = try self.cloneAdapters(original.last);
    return spec;
}

pub fn cloneAdapters(self: *FnLowerer, last: ?usize) anyerror!?usize {
    const id = last orelse return null;
    var stage = self.adapters.items[id];
    stage.previous = try self.cloneAdapters(stage.previous);
    switch (stage.op) {
        .step => |state| stage.op.step.skip = try self.cloneCounter(state.skip),
        .take => |n| stage.op.take = try self.cloneCounter(n),
        .skip => |n| stage.op.skip = try self.cloneCounter(n),
        .skip_while => |sw| stage.op.skip_while.active = try self.cloneCounter(sw.active),
        .enumerate => |e| stage.op.enumerate.counter = try self.cloneCounter(e.counter),
        .zip => |rhs| stage.op.zip = try self.cloneIterator(rhs),
        .map, .filter, .filter_map, .take_while, .copy => if (stage.previous == self.adapters.items[id].previous) return id,
    }
    try self.adapters.append(self.gpa, stage);
    return self.adapters.items.len - 1;
}

pub fn iteratorHandle(self: *FnLowerer, spec: IterSpec) !Val {
    // A local iterator carries its cursor in Braun variables. Its unique handle
    // identifies the source and immutable adapter chain during lowering.
    const marker = try self.emitEntryAlloca(8, 8);
    try self.b.store64(marker, try self.b.constU64(0), 0);
    // Tuple destructuring creates fresh field addresses. Carry the local
    // descriptor identity through those copies in the opaque handle type.
    const token = try self.tctx.internArray(self.gpa, typeck.TY_VOID, marker);
    const ty = try self.tctx.internTuple(self.gpa, &.{try self.tctx.internPtr(self.gpa, token, false)});
    var local = spec;
    local.handle_ty = ty;
    try self.iterators.put(self.gpa, marker, local);
    return Val{ .kind = .agg_ptr, .ty = ty, .val = marker };
}

pub fn tuplePair(self: *FnLowerer, left: Val, right: Val) !Val {
    const ty = try self.tctx.internTuple(self.gpa, &.{ left.ty, right.ty });
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const second = self.tupleField(ty, 1) orelse return error.UnsupportedConstruct;
    try self.emitStoreTyped(slot, 0, left.ty, left);
    try self.emitStoreTyped(slot, second.offset, right.ty, right);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn filterItem(self: *FnLowerer, node: IterCallable, item: Val, header: BlockId) anyerror!void {
    const layout = self.tctx.layoutOf(item.ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    try self.emitStoreTyped(slot, 0, item.ty, item);
    const pred = try node.invoke(self, .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, item.ty, false), .val = slot }, typeck.TY_BOOL);
    const accepted = try self.b.createBlock();
    try self.b.branch(try self.toScalar(pred), accepted, header);
    self.b.switchToBlock(accepted);
    try self.b.sealBlock(accepted);
}

// A reversed enumerate or step_by counts outputs of its immediate input,
// including earlier strides.
fn remainingAt(self: *FnLowerer, spec: IterSpec, last: ?usize) anyerror!ValueId {
    const stage = self.adapters.items[last orelse return remainingItems(self, spec)];
    const n = try remainingAt(self, spec, stage.previous);
    if (stage.op != .step) return n;
    const b = &self.b;
    const stride = stage.op.step;
    const skip = try b.readVar(stride.skip, b.current_block);
    const tail = try b.cmp(.cmp_ult, skip, try b.urem(n, stride.width));
    return b.add(try b.udiv(n, stride.width), tail);
}

fn remainingItems(self: *FnLowerer, spec: IterSpec) !ValueId {
    if (spec.builtin != .none or spec.next_fn != null) return error.UnsupportedConstruct;
    const b = &self.b;
    const n = try b.sub(try b.readVar(spec.end, b.current_block), try b.readVar(spec.index, b.current_block));
    if (spec.mode != .chunks) return n;
    const width = spec.mode.chunks.width;
    const full = try b.udiv(n, width);
    if (spec.mode.chunks.exact) return full;
    return b.add(full, try b.cmp(.cmp_ne, try b.urem(n, width), try b.constU64(0)));
}

fn preservesItem(stage: Adapter) bool {
    return switch (stage.op) {
        .step, .take, .skip, .filter, .take_while, .skip_while => true,
        .zip, .map, .filter_map, .copy, .enumerate => false,
    };
}

pub fn applyAdapters(self: *FnLowerer, spec: IterSpec, last: ?usize, input: Val, header: BlockId, done: BlockId) anyerror!Val {
    const stage = self.adapters.items[last orelse return input];
    var upstream = spec;
    if (!preservesItem(stage)) upstream.item_hint = typeck.TY_ERROR;
    const item = try self.applyAdapters(upstream, stage.previous, input, header, done);
    switch (stage.op) {
        .step => |state| {
            const b = &self.b;
            const skip = try b.readVar(state.skip, b.current_block);
            const zero = try b.constU64(0);
            const take = if (spec.reverse == state.reverse) blk: {
                const ready = try b.cmp(.cmp_eq, skip, zero);
                const next = try b.sub(try b.select(.u64, ready, state.width, skip), try b.constU64(1));
                try b.writeVar(state.skip, b.current_block, next);
                break :blk ready;
            } else blk: {
                const n = try remainingAt(self, spec, stage.previous);
                break :blk try b.cmp(.cmp_eq, try b.urem(n, state.width), skip);
            };
            const accepted = try b.createBlock();
            try b.branch(take, accepted, header);
            b.switchToBlock(accepted);
            try b.sealBlock(accepted);
            return item;
        },
        .take, .skip => |remaining| {
            const n = try self.b.readVar(remaining, self.b.current_block);
            const one = try self.b.constU64(1);
            if (stage.op == .take) {
                try self.b.writeVar(remaining, self.b.current_block, try self.b.sub(n, one));
            } else {
                const zero = try self.b.constU64(0);
                const keep = try self.b.cmp(.cmp_eq, n, zero);
                try self.b.writeVar(remaining, self.b.current_block, try self.b.select(.u64, keep, zero, try self.b.sub(n, one)));
                const accepted = try self.b.createBlock();
                try self.b.branch(keep, accepted, header);
                self.b.switchToBlock(accepted);
                try self.b.sealBlock(accepted);
            }
            return item;
        },
        .filter_map => |node| {
            const opt = try node.invoke(self, item, typeck.TY_ERROR);
            if (self.tctx.types.items(.tag)[opt.ty] != .option_ty) return error.UnsupportedConstruct;
            const accepted = try self.b.createBlock();
            try self.b.branch(try self.b.load64(opt.val, 0), accepted, header);
            self.b.switchToBlock(accepted);
            try self.b.sealBlock(accepted);
            return self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]);
        },
        .zip => |rhs| {
            var side = rhs;
            if (rhs.zip_reverse != spec.reverse) side.reverse = !side.reverse;
            const opt = try self.consumeIterator(side, .next, typeck.TY_ERROR);
            const some = try self.b.createBlock();
            try self.b.branch(try self.b.load64(opt.val, 0), some, done);
            self.b.switchToBlock(some);
            try self.b.sealBlock(some);
            return self.tuplePair(item, try self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]));
        },
        .map => |node| return node.invoke(self, item, spec.item_hint),
        .copy => |clone| {
            const ty = self.tctx.derefType(item.ty);
            const value = try self.emitLoadTyped(item.val, 0, ty);
            if (clone) return self.emitDeepClone(value, ty);
            return value;
        },
        .filter => |node| {
            try self.filterItem(node, item, header);
            return item;
        },
        .take_while => |node| {
            try self.filterItem(node, item, done);
            return item;
        },
        .skip_while => |sw| {
            const skipping = try self.b.readVar(sw.active, self.b.current_block);
            const check_blk = try self.b.createBlock();
            const pass_blk = try self.b.createBlock();
            try self.b.branch(skipping, check_blk, pass_blk);
            self.b.switchToBlock(check_blk);
            try self.b.sealBlock(check_blk);
            const layout = self.tctx.layoutOf(item.ty);
            const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            try self.emitStoreTyped(slot, 0, item.ty, item);
            const pred = try sw.pred.invoke(self, .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, item.ty, false), .val = slot }, typeck.TY_BOOL);
            const stop_blk = try self.b.createBlock();
            try self.b.branch(try self.toScalar(pred), header, stop_blk);
            self.b.switchToBlock(stop_blk);
            try self.b.sealBlock(stop_blk);
            try self.b.writeVar(sw.active, stop_blk, try self.b.constU64(0));
            try self.b.jump(pass_blk);
            self.b.switchToBlock(pass_blk);
            try self.b.sealBlock(pass_blk);
            return item;
        },
        .enumerate => |state| {
            var i = try self.b.readVar(state.counter, self.b.current_block);
            if (state.reverse == spec.reverse) {
                try self.b.writeVar(state.counter, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
            } else {
                i = try self.b.add(i, try remainingAt(self, spec, stage.previous));
            }
            return self.tuplePair(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = i }, item);
        },
    }
}

pub fn collectItem(self: *FnLowerer, result: *Val, item: Val) anyerror!void {
    switch (self.tctx.types.items(.tag)[result.ty]) {
        .map_ty => {
            const k = self.tupleField(item.ty, 0) orelse return error.UnsupportedConstruct;
            const v = self.tupleField(item.ty, 1) orelse return error.UnsupportedConstruct;
            _ = try self.collectionInsert(result.*, try self.emitLoadTyped(item.val, k.offset, k.ty), try self.emitLoadTyped(item.val, v.offset, v.ty));
            if (self.tctx.types.items(.a)[result.ty] == typeck.TY_ERROR and self.tctx.types.items(.b)[result.ty] == typeck.TY_ERROR)
                result.ty = try self.tctx.internMap(self.gpa, k.ty, v.ty);
        },
        .set_ty => {
            _ = try self.collectionInsert(result.*, item, null);
            if (self.tctx.types.items(.a)[result.ty] == typeck.TY_ERROR)
                result.ty = try self.tctx.internSet(self.gpa, item.ty);
        },
        .string_ty => switch (item.ty) {
            typeck.TY_U8 => try self.pushVec(result.*, item),
            typeck.TY_CHAR => try self.pushChar(result.*, try self.toScalar(item)),
            else => try self.extendVec(result.*, item),
        },
        .vec_ty => {
            if (self.isDeque(result.ty)) {
                result.ty = try self.tctx.internDeque(self.gpa, item.ty);
                try self.pushDeque(result.*, item, false);
            } else {
                result.ty = try self.tctx.internVec(self.gpa, item.ty);
                try self.pushVec(result.*, item);
            }
        },
        else => return error.UnsupportedConstruct,
    }
}

const IterCmp = enum { cmp, partial_cmp, eq, ne, lt, le, gt, ge };

pub fn compareIterators(self: *FnLowerer, lhs: IterSpec, rhs: IterSpec, op: IterCmp) anyerror!Val {
    const b = &self.b;
    const header = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(header);
    b.switchToBlock(header);
    const left = try self.consumeIterator(lhs, .next, typeck.TY_ERROR);
    const right = try self.consumeIterator(rhs, .next, typeck.TY_ERROR);
    // Option orders None before Some and compares only live payloads.
    // Equal Some pairs advance, while two exhausted cursors finish equal.
    const order: FnLowerer.KeyOrder = if (op == .eq or op == .ne)
        .{ .equal = try self.emitGenericEq(left, right), .less = NONE }
    else
        try self.compareKeys(left, right);
    const same = order.equal;
    try b.branch(try b.bitAnd(same, try b.load64(left.val, 0)), header, done);
    try b.sealBlock(header);
    b.switchToBlock(done);
    try b.sealBlock(done);
    const result = switch (op) {
        .cmp => return self.orderingValue(order),
        .partial_cmp => return self.emitOptionSome(try self.orderingValue(order), typeck.TY_ERROR),
        .eq => same,
        .ne => try b.cmp(.cmp_eq, same, try b.constU64(0)),
        .lt => order.less,
        .le => try b.bitOr(order.less, same),
        .gt => try b.cmp(.cmp_eq, try b.bitOr(order.less, same), try b.constU64(0)),
        .ge => try b.cmp(.cmp_eq, order.less, try b.constU64(0)),
    };
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = result };
}

fn chainRangeHint(self: *FnLowerer, spec: IterSpec) !TypeId {
    var current = spec.last;
    while (current) |id| : (current = self.adapters.items[id].previous) {
        if (!preservesItem(self.adapters.items[id])) return typeck.TY_ERROR;
    }
    if (spec.flat_map != null) return typeck.TY_ERROR;
    if (spec.builtin == .chain) {
        const left = self.iterators.get(spec.source.val) orelse return typeck.TY_ERROR;
        return chainRangeHint(self, left);
    }
    const ty = self.tctx.derefAll(spec.source.ty);
    if (ty >= self.tctx.types.len or spec.builtin != .none or spec.mode != .elements) return typeck.TY_ERROR;
    const tag = self.tctx.types.items(.tag)[ty];
    if (tag == .range_ty) return ty;
    if (spec.borrow or (tag != .array and tag != .vec_ty)) return typeck.TY_ERROR;
    const elem = self.tctx.types.items(.a)[ty];
    if (!self.tctx.isInt(elem)) return typeck.TY_ERROR;
    return self.tctx.internRangeKind(self.gpa, elem, .exclusive);
}

pub fn chainNext(self: *FnLowerer, spec: IterSpec, rhs: ValueId) anyerror!Val {
    // Each child owns its adapters. Fuse the left cursor on its first None.
    const left = try self.b.createBlock();
    const right = try self.b.createBlock();
    const join = try self.b.createBlock();
    const selected = self.allocVarId();
    const fused = if (spec.reverse) spec.end else spec.index;
    try self.b.branch(try self.b.readVar(fused, self.b.current_block), right, left);
    self.b.switchToBlock(left);
    try self.b.sealBlock(left);
    var first = self.iterators.get(if (spec.reverse) rhs else spec.source.val) orelse return error.UnsupportedConstruct;
    if (spec.reverse) first.reverse = !first.reverse;
    const a = try self.consumeIterator(first, .next, typeck.TY_ERROR);
    try self.b.writeVar(selected, self.b.current_block, a.val);
    try self.b.branch(try self.b.load64(a.val, 0), join, right);

    self.b.switchToBlock(right);
    try self.b.sealBlock(right);
    try self.b.writeVar(fused, right, try self.b.constU64(1));
    var other = self.iterators.get(if (spec.reverse) spec.source.val else rhs) orelse return error.UnsupportedConstruct;
    if (spec.reverse) other.reverse = !other.reverse;
    other.item_hint = self.tctx.types.items(.a)[a.ty];
    const b = try self.consumeIterator(other, .next, typeck.TY_ERROR);
    if (a.ty != b.ty) return error.UnsupportedConstruct;
    try self.b.writeVar(selected, self.b.current_block, b.val);
    try self.b.jump(join);
    self.b.switchToBlock(join);
    try self.b.sealBlock(join);
    return .{ .kind = .agg_ptr, .ty = a.ty, .val = try self.b.readVar(selected, join) };
}

pub fn bindCaptures(self: *FnLowerer, env_ptr: ValueId, captures: []const CaptureField) !void {
    for (captures) |cf| {
        // FnMut calls must update the same capture storage on every invocation.
        const slot_ptr = if (cf.by_slot_ptr)
            try self.b.load64(env_ptr, cf.field_offset)
        else
            try self.b.gep(env_ptr, try self.b.constU64(cf.field_offset), 1);
        const kind: LocalKind = if (cf.is_pair) pairLocal(self.tctx, cf.ty, true) else if (self.tctx.isAggregate(cf.ty)) .agg_slot else .scalar_slot;
        try self.locals.append(self.gpa, .{ .name = cf.name, .kind = kind, .ty = cf.ty, .slot_a = slot_ptr });
    }
}

pub fn generatorHint(self: *FnLowerer, spec: IterSpec, consumer: Consumer, hint: TypeId) TypeId {
    var cursor = spec.last;
    while (cursor) |id| {
        const stage = self.adapters.items[id];
        if (!preservesItem(stage)) return typeck.TY_ERROR;
        cursor = stage.previous;
    }
    if (hint < self.tctx.types.len) {
        const tag = self.tctx.types.items(.tag)[hint];
        if ((consumer == .collect and tag == .vec_ty) or (consumer == .next and tag == .option_ty))
            return self.tctx.types.items(.a)[hint];
    }
    return spec.item_hint;
}

pub fn fromFnItem(self: *FnLowerer, spec: IterSpec, elem: TypeId, exhausted: BlockId) anyerror!Val {
    const hint = if (elem == typeck.TY_ERROR) typeck.TY_ERROR else try self.tctx.internOption(self.gpa, elem);
    const env = if (spec.source.kind == .void_val) null else spec.source;
    const opt = try spec.builtin.from_fn.invokeWithEnv(self, null, hint, env);
    if (self.tctx.types.items(.tag)[opt.ty] != .option_ty) return error.UnsupportedConstruct;
    const some = try self.b.createBlock();
    try self.b.branch(try self.b.load64(opt.val, 0), some, exhausted);
    self.b.switchToBlock(some);
    try self.b.sealBlock(some);
    return self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]);
}

pub fn ownsDeque(self: *FnLowerer, spec: IterSpec) bool {
    return spec.builtin == .none and spec.flat_map == null and !spec.borrow and self.isDeque(spec.source.ty);
}

// Both forward and reverse consumers leave a single logical interval.
pub fn dropDequeIterator(self: *FnLowerer, spec: IterSpec) anyerror!void {
    const sequence = spec.source;
    const b = &self.b;
    const first = try b.readVar(spec.index, b.current_block);
    const end = try b.readVar(spec.end, b.current_block);
    try b.store64(sequence.val, try self.dequeIndex(sequence, first), 24);
    try b.store64(sequence.val, try b.sub(end, first), 8);
    try self.dropValue(sequence);
}

pub fn consumeIterator(self: *FnLowerer, spec_in: IterSpec, consumer: Consumer, hint: TypeId) anyerror!Val {
    var spec = spec_in;
    if (consumer == .count and spec.full_span != null and spec.last == null and !spec.cycle) {
        // A complete u64 domain cannot be counted in usize. Reject that
        // overflow immediately, without walking 2^64 elements.
        const full = try self.b.readVar(spec.full_span.?, self.b.current_block);
        try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, full, try self.b.constU64(0)));
        const n = try remainingItems(self, spec);
        try self.b.writeVar(spec.index, self.b.current_block, try self.b.readVar(spec.end, self.b.current_block));
        return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = n };
    }
    // Give tuple expressions their field types before the map closure chooses a layout.
    const fallible_collect = consumer == .collect and hint < self.tctx.types.len and self.tctx.types.items(.tag)[hint] == .result_ty;
    const destination = switch (consumer) {
        .extend => |dest| dest.ty,
        .collect => if (fallible_collect) self.tctx.types.items(.a)[hint] else hint,
        else => typeck.TY_ERROR,
    };
    if (destination < self.tctx.types.len) switch (self.tctx.types.items(.tag)[destination]) {
        .vec_ty, .set_ty => {
            const elem = self.tctx.types.items(.a)[destination];
            if (fallible_collect) {
                spec.item_hint = try self.tctx.internResult(self.gpa, elem, self.tctx.types.items(.b)[hint]);
            } else if (elem != typeck.TY_ERROR) spec.item_hint = elem;
        },
        else => {},
    };
    if (consumer == .rposition) spec.reverse = !spec.reverse;
    if (spec.set_op != null and consumer != .count) return error.UnsupportedConstruct;
    if (consumer == .collect and self.tctx.isFatSlice(hint) and self.tctx.types.items(.tag)[hint] == .box_ty) {
        const owner = if (self.tctx.types.items(.b)[hint] == 0) "Box" else "Arc";
        const inner = self.tctx.derefType(hint);
        // Reuse String UTF-8 encoding and Vec item inference, then move the allocation.
        const elem = self.tctx.sliceElemType(hint) orelse return error.UnsupportedConstruct;
        const buffer_ty = if (inner == typeck.TY_STR)
            try self.tctx.internString(self.gpa)
        else
            try self.tctx.internVec(self.gpa, elem);
        const buffer = try self.consumeIterator(spec, .collect, buffer_ty);
        return self.boxSlice(buffer, owner, if (elem == typeck.TY_ERROR) typeck.TY_ERROR else inner);
    }
    var state: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
    var fold_join: ?BlockId = null;
    var collected: ?Val = null;
    const has_accumulator = consumer == .fold and consumer.fold.init != null;
    if (has_accumulator) {
        const init_hint = if (!consumer.fold.fallible) hint else if (hint < self.tctx.types.len) switch (self.tctx.types.items(.tag)[hint]) {
            .option_ty, .result_ty => self.tctx.types.items(.a)[hint],
            else => typeck.TY_ERROR,
        } else typeck.TY_ERROR;
        const init = try self.lowerExprWithHint(consumer.fold.init.?, init_hint);
        const layout = self.tctx.layoutOf(init.ty);
        state = .{ .kind = .agg_ptr, .ty = init.ty, .val = try self.emitEntryAlloca(layout.size, layout.@"align") };
        try self.emitStoreTyped(state.val, 0, state.ty, init);
    }
    const header = try self.b.createBlock();
    const body = try self.b.createBlock();
    const done = try self.b.createBlock();
    const acc = try self.iteratorCounter();
    if (consumer == .nth) {
        const remaining = try self.toScalar(try self.lowerExprWithHint(consumer.nth, typeck.TY_USIZE));
        try self.b.writeVar(acc, self.b.current_block, remaining);
    }
    if (consumer == .rposition) {
        const cur_i = try self.b.readVar(spec.index, self.b.current_block);
        const cur_end = try self.b.readVar(spec.end, self.b.current_block);
        try self.b.writeVar(acc, self.b.current_block, try self.b.sub(cur_end, cur_i));
    }
    // Count the right set once, then only left-only keys for a union.
    // Intersection instead starts empty and counts matching keys.
    if (spec.set_op) |op| {
        if (op.combine) try self.b.writeVar(acc, self.b.current_block, try self.b.load64(op.other.val, 8));
    }
    const acc_hi = if (consumer == .sum or consumer == .product) try self.iteratorCounter() else NONE;
    if (consumer == .product or consumer == .all) try self.b.writeVar(acc, self.b.current_block, try self.b.constU64(1));
    var result: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
    if (consumer == .collect) {
        const target = if (destination < self.tctx.types.len) destination else typeck.TY_ERROR;
        result = switch (self.tctx.types.items(.tag)[target]) {
            .map_ty, .set_ty, .string_ty => try self.newBuffer(target),
            .vec_ty => if (self.isDeque(target)) try self.newBuffer(target) else try self.newVec(typeck.TY_U8),
            else => try self.newVec(typeck.TY_U8),
        };
    }
    try self.b.jump(header);
    self.b.switchToBlock(header);
    // A completed take must stop before polling even a side-effecting source.
    var stage_id = spec.last;
    while (stage_id) |id| {
        const stage = self.adapters.items[id];
        stage_id = stage.previous;
        if (stage.op != .take) continue;
        const available = try self.b.readVar(stage.op.take, self.b.current_block);
        const poll = try self.b.createBlock();
        try self.b.branch(available, poll, done);
        self.b.switchToBlock(poll);
        try self.b.sealBlock(poll);
    }
    const sequence = spec.source;
    var item: Val = undefined;
    if (spec.flat_map) |flat| {
        const upstream = self.iterators.get(sequence.val) orelse return error.UnsupportedConstruct;
        const refill = try self.b.createBlock();
        const mapped = try self.b.createBlock();
        const i = try self.b.readVar(spec.index, header);
        const end = try self.b.readVar(spec.end, header);
        const data = try self.b.readVar(flat.data, header);
        try self.b.branch(try self.b.cmp(.cmp_ult, i, end), body, refill);

        self.b.switchToBlock(refill);
        try self.b.sealBlock(refill);
        const opt = try self.consumeIterator(upstream, .next, typeck.TY_ERROR);
        try self.b.branch(try self.b.load64(opt.val, 0), mapped, done);
        self.b.switchToBlock(mapped);
        try self.b.sealBlock(mapped);
        const outer = try self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]);
        const inner = if (flat.mapper) |mapper| try mapper.invoke(self, outer, typeck.TY_ERROR) else outer;
        if (self.iterators.get(inner.val)) |generator| {
            if (generator.builtin != .from_fn or generator.last != null) return error.UnsupportedConstruct;
            // end indicates an active generator. Keep its environment across next calls.
            try self.b.writeVar(flat.data, self.b.current_block, if (generator.source.kind == .void_val) try self.b.constU64(0) else generator.source.val);
            try self.b.writeVar(spec.end, self.b.current_block, try self.b.constU64(1));
            try self.b.jump(header);
            self.b.switchToBlock(body);
            try self.b.sealBlock(body);
            const exhausted = try self.b.createBlock();
            var active = generator;
            active.source.val = data;
            item = try self.fromFnItem(active, self.generatorHint(spec, consumer, hint), exhausted);
            const yielded = self.b.current_block;
            self.b.switchToBlock(exhausted);
            try self.b.sealBlock(exhausted);
            try self.b.writeVar(spec.end, exhausted, try self.b.constU64(0));
            try self.b.jump(header);
            self.b.switchToBlock(yielded);
        } else {
            const inner_ty = self.tctx.derefAll(inner.ty);
            if (inner_ty >= self.tctx.types.len) return error.UnsupportedConstruct;
            const elem, const inner_data, const inner_count = switch (self.tctx.types.items(.tag)[inner_ty]) {
                .array => .{ self.tctx.types.items(.a)[inner_ty], inner.val, try self.b.constU64(self.tctx.types.items(.b)[inner_ty]) },
                .option_ty => .{ self.tctx.types.items(.a)[inner_ty], try self.b.gep(inner.val, try self.b.constU64(8), 1), try self.b.load64(inner.val, 0) },
                else => blk: {
                    if (inner.kind != .slice and self.tctx.types.items(.tag)[inner_ty] != .vec_ty) return error.UnsupportedConstruct;
                    const slice = try self.coerceToByteSlice(inner);
                    break :blk .{ self.tctx.sliceElemType(slice.ty) orelse return error.UnsupportedConstruct, slice.val, slice.len };
                },
            };
            try self.b.writeVar(flat.data, self.b.current_block, inner_data);
            try self.b.writeVar(spec.end, self.b.current_block, inner_count);
            try self.b.writeVar(spec.index, self.b.current_block, try self.b.constU64(0));
            try self.b.jump(header);

            self.b.switchToBlock(body);
            try self.b.sealBlock(body);
            const ptr = try self.b.gep(data, i, @max(self.tctx.layoutOf(elem).size, 1));
            try self.b.writeVar(spec.index, body, try self.b.add(i, try self.b.constU64(1)));
            item = if (inner.kind == .slice or inner_ty != inner.ty)
                .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, self.tctx.types.items(.tag)[inner.ty] == .ref_mut), .val = ptr }
            else
                try self.emitLoadTyped(ptr, 0, elem);
        }
    } else if (spec.builtin == .path_ancestors) {
        try self.b.branch(try self.b.readVar(spec.index, header), body, done);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        item = sequence;
        item.len = try self.b.readVar(spec.end, body);
        const parent = try self.pathComponent(item, "parent", item.val);
        const next = try self.emitLoadTyped(parent.val, 8, item.ty);
        try self.b.writeVar(spec.index, self.b.current_block, try self.b.load64(parent.val, 0));
        try self.b.writeVar(spec.end, self.b.current_block, next.len);
    } else if (spec.builtin == .from_fn) {
        try self.b.jump(body);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        item = try self.fromFnItem(spec, self.generatorHint(spec, consumer, hint), done);
    } else if (spec.builtin == .repeat) {
        try self.b.jump(body);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        item = sequence;
    } else if (spec.builtin == .repeat_with) {
        try self.b.jump(body);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        item = try spec.builtin.repeat_with.invoke(self, null, self.generatorHint(spec, consumer, hint));
    } else if (spec.builtin != .none or spec.next_fn != null) {
        const opt = try self.pollIterator(spec);
        if (self.tctx.types.items(.tag)[opt.ty] != .option_ty) return error.UnsupportedConstruct;
        try self.b.branch(try self.b.load64(opt.val, 0), body, done);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        item = try self.emitLoadTyped(opt.val, 8, self.tctx.types.items(.a)[opt.ty]);
    } else {
        const source_ty = self.tctx.derefAll(sequence.ty);
        const source_tag = self.tctx.types.items(.tag)[source_ty];
        const declared = self.tctx.sliceElemType(sequence.ty) orelse self.tctx.types.items(.a)[source_ty];
        const elem = if (source_tag == .option_ty and declared == typeck.TY_ERROR)
            self.generatorHint(spec, consumer, hint)
        else
            declared;
        const map_layout = if (source_tag == .map_ty) try self.collectionLayout(source_ty) else null;
        const elem_stride = if (map_layout) |layout| layout.stride else @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
        const slice_ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), spec.mutable);
        switch (spec.mode) {
            .char_indices => {
                const i = try self.b.readVar(spec.index, header);
                const end = try self.b.readVar(spec.end, header);
                try self.b.branch(try self.b.cmp(.cmp_ult, i, end), body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const scalar = try self.readScalarAt(try self.b.gep(sequence.val, i, 1));
                try self.b.writeVar(spec.index, body, try self.b.add(i, scalar.width));
                item = try self.tuplePair(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = i }, scalar.ch);
            },
            .elements => {
                var i = try self.b.readVar(spec.index, header);
                var end = try self.b.readVar(spec.end, header);
                if (spec.cycle) {
                    // An empty interval stays empty, so zip can terminate.
                    const exhausted = try self.b.cmp(.cmp_eq, i, end);
                    if (spec.reverse) {
                        end = try self.b.select(.u64, exhausted, spec.cycle_start, end);
                    } else {
                        i = try self.b.select(.u64, exhausted, spec.cycle_start, i);
                    }
                }
                if (spec.unbounded) {
                    try self.b.jump(body);
                } else if (spec.full_span) |id| {
                    const full = try self.b.readVar(id, header);
                    try self.b.branch(try self.b.bitOr(full, try self.b.cmp(.cmp_ne, i, end)), body, done);
                } else try self.b.branch(try self.b.cmp(.cmp_ult, i, end), body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                if (spec.full_span) |id| try self.b.writeVar(id, body, try self.b.constU64(0));
                const one = try self.b.constU64(1);
                const advanced = if (spec.reverse) try self.b.sub(end, one) else try self.b.add(i, one);
                try self.b.writeVar(if (spec.reverse) spec.end else spec.index, body, advanced);
                const pos = if (spec.reverse) advanced else i;
                const ptr = if (source_tag == .range_ty)
                    try self.b.add(sequence.val, pos)
                else if (self.isDeque(source_ty))
                    try self.dequePtr(.{ .kind = .agg_ptr, .ty = source_ty, .val = sequence.val }, pos)
                else
                    try self.b.gep(sequence.val, pos, elem_stride);
                if (source_tag == .range_ty) {
                    item = if (elem == typeck.TY_U128 or elem == typeck.TY_I128)
                        try self.wideBinary(.plus, try self.emitLoadTyped(sequence.val, 0, elem), .{ .kind = .int128, .ty = elem, .val = pos, .len = try self.b.constU64(0) })
                    else
                        .{ .kind = .scalar, .ty = elem, .val = ptr };
                } else if (map_layout) |layout| {
                    const val_ty = self.tctx.types.items(.b)[source_ty];
                    const val_ptr = try self.b.gep(ptr, try self.b.constU64(layout.value_offset), 1);
                    const key: Val = if (spec.borrow) .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, false), .val = ptr } else try self.emitLoadTyped(ptr, 0, elem);
                    const value: Val = if (spec.borrow) .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, val_ty, spec.mutable), .val = val_ptr } else try self.emitLoadTyped(val_ptr, 0, val_ty);
                    item = switch (spec.projection) {
                        .keys => key,
                        .values => value,
                        .pairs => try self.tuplePair(key, value),
                    };
                } else {
                    item = if (spec.borrow) .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, spec.mutable), .val = ptr } else try self.emitLoadTyped(ptr, 0, elem);
                }
            },
            .chunks => |chunk| {
                const i = try self.b.readVar(spec.index, header);
                const end = try self.b.readVar(spec.end, header);
                const rem = try self.b.sub(end, i);
                const full = try self.b.cmp(.cmp_ule, chunk.width, rem);
                const chunk_n = if (chunk.exact) chunk.width else if (spec.reverse) blk: {
                    const tail = try self.b.urem(rem, chunk.width);
                    break :blk try self.b.select(.u64, try self.b.cmp(.cmp_ne, tail, try self.b.constU64(0)), tail, chunk.width);
                } else try self.b.select(.u64, full, chunk.width, rem);
                const has = if (chunk.exact) full else try self.b.cmp(.cmp_ult, i, end);
                try self.b.branch(has, body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const pos = if (spec.reverse) try self.b.sub(end, chunk_n) else i;
                try self.b.writeVar(if (spec.reverse) spec.end else spec.index, body, if (spec.reverse) pos else try self.b.add(i, chunk_n));
                item = .{ .kind = .slice, .ty = slice_ty, .val = try self.b.gep(sequence.val, pos, elem_stride), .len = chunk_n };
            },
            .windows => |win_n| {
                const i = try self.b.readVar(spec.index, header);
                const end = try self.b.readVar(spec.end, header);
                const has = try self.b.cmp(.cmp_ult, i, end);
                try self.b.branch(has, body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const one = try self.b.constU64(1);
                const pos = if (spec.reverse) try self.b.sub(end, one) else i;
                try self.b.writeVar(if (spec.reverse) spec.end else spec.index, body, if (spec.reverse) pos else try self.b.add(i, one));
                item = .{ .kind = .slice, .ty = slice_ty, .val = try self.b.gep(sequence.val, pos, elem_stride), .len = win_n };
            },
            .whitespace => {
                const i = try self.b.readVar(spec.index, header);
                const end = try self.b.readVar(spec.end, header);
                const boundary = try self.helper(.str_boundary);
                const zero = try self.b.constU64(0);
                const skip = try self.b.call(boundary, .u64, &.{ try self.b.gep(sequence.val, i, 1), try self.b.sub(end, i), zero, zero });
                const start = try self.b.add(i, skip);
                try self.b.branch(try self.b.cmp(.cmp_ult, start, end), body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const ptr = try self.b.gep(sequence.val, start, 1);
                const len = try self.b.call(boundary, .u64, &.{ ptr, try self.b.sub(end, start), try self.b.constU64(1), zero });
                try self.b.writeVar(spec.index, body, try self.b.add(start, len));
                item = .{ .kind = .slice, .ty = sequence.ty, .val = ptr, .len = len };
            },
            .split => |sp| {
                const yield_match = sp.kind == .match_indices or sp.kind == .matches;
                const is_done = try self.b.readVar(sp.done, header);
                try self.b.branch(try self.b.cmp(.cmp_eq, is_done, try self.b.constU64(0)), body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const start_i = try self.b.readVar(spec.index, body);
                const end = try self.b.readVar(spec.end, body);
                const scan_hdr = try self.b.createBlock();
                const scan_body = try self.b.createBlock();
                const scan_step = try self.b.createBlock();
                const hit_sep = try self.b.createBlock();
                const hit_end = try self.b.createBlock();
                const emit_blk = try self.b.createBlock();
                const cur_v = self.allocVarId();
                const seg_end_v = self.allocVarId();
                const match_start_v = self.allocVarId();
                try self.b.writeVar(cur_v, body, start_i);
                try self.b.writeVar(match_start_v, body, start_i);
                // An empty pattern matches once before the first scalar, then after each scalar.
                const empty = if (sp.pattern) |pat| try self.b.cmp(.cmp_eq, pat.len, try self.b.constU64(0)) else null;
                if (sp.started) |started| {
                    const first = try self.b.cmp(.cmp_eq, try self.b.readVar(started, body), try self.b.constU64(0));
                    try self.b.writeVar(started, body, try self.b.constU64(1));
                    try self.b.writeVar(seg_end_v, body, start_i);
                    try self.b.branch(try self.b.bitAnd(first, empty.?), emit_blk, scan_hdr);
                } else try self.b.jump(scan_hdr);
                self.b.switchToBlock(scan_hdr);
                const cur = try self.b.readVar(cur_v, scan_hdr);
                try self.b.branch(try self.b.cmp(.cmp_ult, cur, end), scan_body, hit_end);
                self.b.switchToBlock(scan_body);
                try self.b.sealBlock(scan_body);
                const eptr = try self.b.gep(sequence.val, cur, elem_stride);
                const scalar = if (source_ty == typeck.TY_STR and sp.kind != .lines) try self.readScalarAt(eptr) else null;
                const step = if (scalar) |sc| sc.width else try self.b.constU64(1);
                const pred_v: Val = if (sp.pattern) |pat| blk: {
                    const remaining = try self.b.sub(end, cur);
                    const n = try self.b.select(.u64, try self.b.cmp(.cmp_ult, remaining, pat.len), remaining, pat.len);
                    break :blk .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.call(try ensureBytesEqFn(self.gpa, self.out), .u64, &.{ eptr, n, pat.val, pat.len }) };
                } else if (sp.delimiter) |sep| blk: {
                    const ch = if (scalar) |sc| sc.ch.val else try self.b.load8(eptr, 0);
                    break :blk .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, ch, sep) };
                } else try sp.pred.invoke(self, if (scalar) |sc| sc.ch else .{
                    .kind = .scalar,
                    .ty = try self.tctx.internRef(self.gpa, elem, false),
                    .val = eptr,
                }, typeck.TY_BOOL);
                try self.b.branch(try self.toScalar(pred_v), hit_sep, scan_step);
                self.b.switchToBlock(scan_step);
                try self.b.sealBlock(scan_step);
                try self.b.writeVar(cur_v, scan_step, try self.b.add(cur, step));
                try self.b.jump(scan_hdr);
                try self.b.sealBlock(scan_hdr);
                self.b.switchToBlock(hit_sep);
                try self.b.sealBlock(hit_sep);
                const matched = if (sp.pattern) |pat| try self.b.select(.u64, empty.?, step, pat.len) else step;
                const after = try self.b.add(cur, matched);
                const match_start_i = if (empty) |zero| try self.b.select(.u64, zero, after, cur) else cur;
                // Only CR directly before LF belongs to the terminator.
                const segment_end = if (sp.kind == .lines) blk: {
                    const nonempty = try self.b.cmp(.cmp_ult, start_i, cur);
                    const offset = try self.b.select(.u64, nonempty, try self.b.constU64(1), try self.b.constU64(0));
                    const prior = try self.b.sub(cur, offset);
                    const byte = try self.b.load8(try self.b.gep(sequence.val, prior, 1), 0);
                    break :blk try self.b.select(.u64, try self.b.cmp(.cmp_eq, byte, try self.b.constU64('\r')), prior, cur);
                } else if (sp.kind == .inclusive or yield_match) after else match_start_i;
                try self.b.writeVar(match_start_v, hit_sep, match_start_i);
                try self.b.writeVar(seg_end_v, hit_sep, segment_end);
                try self.b.writeVar(spec.index, hit_sep, after);
                try self.b.jump(emit_blk);
                self.b.switchToBlock(hit_end);
                try self.b.sealBlock(hit_end);
                try self.b.writeVar(seg_end_v, hit_end, end);
                try self.b.writeVar(sp.done, hit_end, try self.b.constU64(1));
                if (yield_match)
                    try self.b.jump(done)
                else if (sp.kind != .plain)
                    try self.b.branch(try self.b.cmp(.cmp_ult, start_i, end), emit_blk, done)
                else
                    try self.b.jump(emit_blk);
                self.b.switchToBlock(emit_blk);
                try self.b.sealBlock(emit_blk);
                const seg_end = try self.b.readVar(seg_end_v, emit_blk);
                if (yield_match) {
                    const match_start = try self.b.readVar(match_start_v, emit_blk);
                    const slice = Val{ .kind = .slice, .ty = sequence.ty, .val = try self.b.gep(sequence.val, match_start, elem_stride), .len = try self.b.sub(seg_end, match_start) };
                    item = if (sp.kind == .matches) slice else try self.tuplePair(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = match_start }, slice);
                } else {
                    item = .{ .kind = .slice, .ty = if (source_ty == typeck.TY_STR) sequence.ty else slice_ty, .val = try self.b.gep(sequence.val, start_i, elem_stride), .len = try self.b.sub(seg_end, start_i) };
                    if (sp.yield_path_buf) item = try self.copyBuffer(try self.pathBufType(), item);
                }
            },
        }
    }
    item = try self.applyAdapters(spec, spec.last, item, header, done);
    switch (consumer) {
        .min, .max, .min_by_key, .max_by_key, .last => {
            // The first yielded item initializes the payload, even after filtering.
            const opt_ty = try self.tctx.internOption(self.gpa, item.ty);
            const layout = self.tctx.layoutOf(opt_ty);
            result = .{ .kind = .agg_ptr, .ty = opt_ty, .val = try self.emitEntryAlloca(layout.size, layout.@"align") };
            if (consumer != .last) {
                // Evaluate the key once per yielded item, including the first.
                const keyed = consumer == .min_by_key or consumer == .max_by_key;
                const key = if (keyed) blk: {
                    const input = self.tctx.layoutOf(item.ty);
                    const slot = try self.emitEntryAlloca(input.size, input.@"align");
                    try self.emitStoreTyped(slot, 0, item.ty, item);
                    const callable = if (consumer == .min_by_key) consumer.min_by_key else consumer.max_by_key;
                    break :blk try self.iterCallable(callable).invoke(self, .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, item.ty, false), .val = slot }, typeck.TY_ERROR);
                } else item;
                const key_layout = self.tctx.layoutOf(key.ty);
                const saved = if (keyed) try self.emitEntryAlloca(key_layout.size, key_layout.@"align") else result.val;
                const offset: u32 = if (keyed) 0 else 8;
                const compare = try self.b.createBlock();
                const replace = try self.b.createBlock();
                try self.b.branch(try self.b.readVar(acc, self.b.current_block), compare, replace);
                self.b.switchToBlock(compare);
                try self.b.sealBlock(compare);
                const best = try self.emitLoadTyped(saved, offset, key.ty);
                const less = try self.emitGenericLt(key, best);
                // min keeps the first equal item, max keeps the last.
                if (consumer == .min or consumer == .min_by_key) try self.b.branch(less, replace, header) else try self.b.branch(less, header, replace);
                self.b.switchToBlock(replace);
                try self.b.sealBlock(replace);
                if (keyed) try self.emitStoreTyped(saved, offset, key.ty, key);
            }
            try self.emitStoreTyped(result.val, 8, item.ty, item);
            try self.b.writeVar(acc, self.b.current_block, try self.b.constU64(1));
        },
        .fold => |fold| {
            var step = if (has_accumulator)
                try self.invokeInlineCallableArgs(fold.callable, &.{ try self.emitLoadTyped(state.val, 0, state.ty), item }, if (fold.fallible) hint else state.ty)
            else
                try self.invokeInlineCallable(fold.callable, item, hint);
            if (fold.fallible) {
                const some = switch (self.tctx.types.items(.tag)[step.ty]) {
                    .option_ty => true,
                    .result_ty => false,
                    else => return error.UnsupportedConstruct,
                };
                const layout = self.tctx.layoutOf(step.ty);
                result = .{ .kind = .agg_ptr, .ty = step.ty, .val = try self.emitEntryAlloca(layout.size, layout.@"align") };
                const advance = try self.b.createBlock();
                const stop = try self.b.createBlock();
                fold_join = try self.b.createBlock();
                const tag = try self.b.load64(step.val, 0);
                try self.b.branch(try self.b.cmp(if (some) .cmp_ne else .cmp_eq, tag, try self.b.constU64(0)), advance, stop);
                self.b.switchToBlock(stop);
                try self.b.sealBlock(stop);
                try self.emitStoreTyped(result.val, 0, step.ty, step);
                try self.b.jump(fold_join.?);
                self.b.switchToBlock(advance);
                try self.b.sealBlock(advance);
                const payload = self.tctx.types.items(.a)[step.ty];
                if (!has_accumulator and payload != typeck.TY_VOID) return error.UnsupportedConstruct;
                if (has_accumulator) step = try self.emitLoadTyped(step.val, 8, payload);
            }
            if (has_accumulator) try self.emitStoreTyped(state.val, 0, state.ty, step);
        },
        .body => |loop| {
            const saved = self.locals.items.len;
            defer self.locals.shrinkRetainingCapacity(saved);
            try self.bindPattern(loop.pat, item, item.ty);
            try self.loops.append(self.gpa, .{ .continue_blk = header, .break_blk = done, .break_var = null, .break_ty = typeck.TY_VOID, .has_break_val = false });
            defer _ = self.loops.pop();
            _ = try self.lowerBlock(loop.block);
        },
        .any, .all => |node| {
            const pred = try self.toScalar(try self.iterCallable(node).invoke(self, item, typeck.TY_BOOL));
            try self.b.writeVar(acc, self.b.current_block, pred);
            if (consumer == .any) try self.b.branch(pred, done, header) else try self.b.branch(pred, header, done);
        },
        .product, .sum, .count => {
            const value: Val = if (spec.set_op) |op| blk: {
                const present = try self.collectionAccess(op.other, item, .contains, null, .{});
                const increment = if (op.combine) try self.b.cmp(.cmp_eq, present.val, try self.b.constU64(0)) else present.val;
                break :blk .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = increment };
            } else if (consumer == .count) .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(1) } else if (self.tctx.derefType(item.ty) != item.ty) try self.emitLoadTyped(item.val, 0, self.tctx.derefType(item.ty)) else item;
            const total = try self.b.readVar(acc, self.b.current_block);
            if (value.kind == .int128) {
                const hi = try self.b.readVar(acc_hi, self.b.current_block);
                const wide = try self.wideBinary(if (consumer == .product) .star else .plus, pair128(value.ty, total, hi), value);
                try self.b.writeVar(acc_hi, self.b.current_block, wide.len);
                try self.b.writeVar(acc, self.b.current_block, wide.val);
            } else {
                const float = consumer != .count and (self.tctx.isFloat(hint) or self.tctx.isFloat(value.ty));
                const next = if (consumer == .product and float) blk: {
                    // The adapter's output type is only known inside the loop.
                    const seen = try self.b.readVar(acc_hi, self.b.current_block);
                    const lhs = try self.b.select(.u64, seen, total, try self.b.constU64(@bitCast(@as(f64, 1.0))));
                    try self.b.writeVar(acc_hi, self.b.current_block, try self.b.constU64(1));
                    break :blk try self.b.fmul(lhs, value.val);
                } else if (consumer == .product) try self.b.mul(total, value.val) else if (float) try self.b.fadd(total, value.val) else try self.b.add(total, value.val);
                const narrow = float and (hint == typeck.TY_F32 or (hint != typeck.TY_F64 and value.ty == typeck.TY_F32));
                try self.b.writeVar(acc, self.b.current_block, if (narrow) try self.expandF32(try self.packF32(next)) else next);
            }
        },
        .extend => |dest| {
            result = dest;
            const tag = self.tctx.types.items(.tag)[dest.ty];
            var value = item;
            if (tag == .vec_ty or tag == .set_ty) {
                const elem = self.tctx.types.items(.a)[dest.ty];
                if (elem != typeck.TY_ERROR and elem != item.ty) {
                    value = if (self.tctx.derefType(item.ty) == elem)
                        try self.emitLoadTyped(item.val, 0, elem)
                    else if (self.tctx.isInt(item.ty) and self.tctx.isInt(elem))
                        try self.castValue(item, elem)
                    else
                        try self.coercePair(item, elem);
                    if (value.ty != elem) return error.UnsupportedConstruct;
                }
            } else if (tag == .string_ty and self.tctx.derefType(item.ty) == typeck.TY_CHAR) {
                value = try self.loadThroughRefs(item);
            }
            try self.collectItem(&result, value);
        },
        .command_args => |cmd| try self.commandArg(cmd, item),
        .for_each => |node| {
            _ = try self.iterCallable(node).invoke(self, item, typeck.TY_VOID);
        },
        .collect => {
            if (fallible_collect) {
                if (self.tctx.types.items(.tag)[item.ty] != .result_ty) return error.UnsupportedConstruct;
                const ok = self.tctx.types.items(.a)[item.ty];
                const err = self.tctx.types.items(.b)[item.ty];
                if (self.tctx.types.items(.tag)[result.ty] == .vec_ty and !self.isDeque(result.ty))
                    result.ty = try self.tctx.internVec(self.gpa, ok);
                const out_ty = try self.tctx.internResult(self.gpa, result.ty, err);
                const layout = self.tctx.layoutOf(out_ty);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                collected = .{ .kind = .agg_ptr, .ty = out_ty, .val = slot };
                const failed = try self.b.createBlock();
                const advance = try self.b.createBlock();
                fold_join = try self.b.createBlock();
                try self.b.branch(try self.b.load64(item.val, 0), failed, advance);
                self.b.switchToBlock(failed);
                try self.b.sealBlock(failed);
                try self.b.store64(slot, try self.b.constU64(1), 0);
                if (err != typeck.TY_VOID) try self.emitStoreTyped(slot, 8, err, try self.emitLoadTyped(item.val, 8, err));
                try self.dropValue(result);
                try self.b.jump(fold_join.?);
                self.b.switchToBlock(advance);
                try self.b.sealBlock(advance);
                item = try self.emitLoadTyped(item.val, 8, ok);
            }
            // A map can yield another local iterator. Its marker only identifies
            // SSA state here, so move each row into a cursor before storing it.
            if (self.iterators.contains(item.val)) {
                const inner_hint = if (self.tctx.types.items(.tag)[spec.item_hint] == .vec_ty)
                    self.bufferElem(spec.item_hint)
                else
                    typeck.TY_ERROR;
                item = try self.iteratorArgument(item, inner_hint);
            }
            try self.collectItem(&result, item);
        },
        .next, .nth, .find, .position, .rposition => {
            if (consumer == .nth) {
                const remaining = try self.b.readVar(acc, self.b.current_block);
                const skip = try self.b.createBlock();
                const found = try self.b.createBlock();
                try self.b.branch(remaining, skip, found);
                self.b.switchToBlock(skip);
                try self.b.sealBlock(skip);
                try self.b.writeVar(acc, skip, try self.b.sub(remaining, try self.b.constU64(1)));
                try self.b.jump(header);
                self.b.switchToBlock(found);
                try self.b.sealBlock(found);
            }
            if (consumer == .position or consumer == .rposition) {
                const index_cur = try self.b.readVar(acc, self.b.current_block);
                const index = if (consumer == .rposition) try self.b.sub(index_cur, try self.b.constU64(1)) else index_cur;
                const pred_node = if (consumer == .rposition) consumer.rposition else consumer.position;
                const pred = try self.iterCallable(pred_node).invoke(self, item, typeck.TY_BOOL);
                const next_acc = if (consumer == .rposition) index else try self.b.add(index_cur, try self.b.constU64(1));
                try self.b.writeVar(acc, self.b.current_block, next_acc);
                const found = try self.b.createBlock();
                try self.b.branch(try self.toScalar(pred), found, header);
                self.b.switchToBlock(found);
                try self.b.sealBlock(found);
                item = .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = index };
            }
            if (consumer == .find) try self.filterItem(self.iterCallable(consumer.find), item, header);
            // A nested iterator returned by next must outlive this SSA frame.
            if (self.iterators.get(item.val)) |inner| {
                const inner_hint = self.tctx.dynIteratorItem(self.ws, spec.item_hint) orelse typeck.TY_ERROR;
                item = try self.reifyLazyIterator(inner, inner_hint) orelse return error.UnsupportedConstruct;
            }
            result = try self.emitOptionSome(item, hint);
            const join = try self.b.createBlock();
            try self.b.jump(join);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
            try self.b.store64(result.val, try self.b.constU64(0), 0);
            try self.b.jump(join);
            try self.b.sealBlock(header);
            self.b.switchToBlock(join);
            try self.b.sealBlock(join);
            return result;
        },
    }
    if (!self.isTerminated()) try self.b.jump(header);
    try self.b.sealBlock(header);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    if (self.ownsDeque(spec) and switch (consumer) {
        .body, .collect, .count, .sum, .product, .min, .max, .min_by_key, .max_by_key, .last, .for_each, .extend, .command_args => true,
        .fold => |fold| !fold.fallible,
        .next, .nth, .find, .any, .all, .position, .rposition => false,
    }) try self.dropDequeIterator(spec);
    if (collected) |out| {
        try self.b.store64(out.val, try self.b.constU64(0), 0);
        try self.emitStoreTyped(out.val, 8, result.ty, result);
        try self.b.jump(fold_join.?);
        self.b.switchToBlock(fold_join.?);
        try self.b.sealBlock(fold_join.?);
        return out;
    }
    if (consumer == .fold) {
        const final = if (has_accumulator) try self.emitLoadTyped(state.val, 0, state.ty) else state;
        const join = fold_join orelse return final;
        const some = self.tctx.types.items(.tag)[result.ty] == .option_ty;
        try self.b.store64(result.val, try self.b.constU64(@intFromBool(some)), 0);
        if (has_accumulator) try self.emitStoreTyped(result.val, 8, self.tctx.types.items(.a)[result.ty], final);
        try self.b.jump(join);
        self.b.switchToBlock(join);
        try self.b.sealBlock(join);
        return result;
    }
    if (consumer == .min or consumer == .max or consumer == .min_by_key or consumer == .max_by_key or consumer == .last) try self.b.store64(result.val, try self.b.readVar(acc, done), 0);
    if (consumer == .any or consumer == .all) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.readVar(acc, done) };
    if (consumer == .count or consumer == .sum or consumer == .product) {
        const ty = if (consumer == .count) typeck.TY_USIZE else if (self.tctx.isFloat(hint) or self.tctx.isInt(hint)) hint else self.tctx.derefType(item.ty);
        result = .{ .kind = .scalar, .ty = ty, .val = try self.b.readVar(acc, done) };
        if (self.tctx.isInt128(ty)) result = pair128(ty, result.val, try self.b.readVar(acc_hi, done));
        if (consumer == .product and self.tctx.isFloat(ty)) result.val = try self.b.select(.u64, try self.b.readVar(acc_hi, done), result.val, try self.b.constU64(@bitCast(@as(f64, 1.0))));
    }
    return result;
}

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
    if (try self.iteratorSource(source, false)) |spec| return spec;
    const base = self.tctx.derefAll(source.ty);
    const owner = receiverItem(self.tctx, base);
    if (owner == NONE) return error.UnsupportedConstruct;
    const trait = self.ws.interner.lookup("IntoIterator") orelse return error.UnsupportedConstruct;
    var cursor = self.res.first_impl.get(owner);
    while (cursor) |index| {
        const row = self.res.trait_impls.items[index];
        cursor = row.next_for_owner;
        if (row.trait_name != trait) continue;
        const a = &self.ws.files.items(.ast)[row.file_id];
        const info = a.implInfo(row.impl_node);
        for (info.members) |member| {
            const method = self.out.into_iter_items.get(.{ .file = row.file_id, .node = member }) orelse continue;
            var bindings = (self.tctx.nominalSubst(base) orelse return error.UnsupportedConstruct).*;
            bindings.setItemScope(self.res, method);
            const target = try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, row.file_id, info.self_ty, &bindings);
            if (target != source.ty) continue;
            if (try self.forwardedIterator(source, method)) |spec| return spec;
            const result = try self.emitGenericItemCall(method, target, source, &.{}, null, typeck.TY_ERROR);
            return self.iterators.get(result.val) orelse
                (try self.iteratorSource(result, false)) orelse return error.UnsupportedConstruct;
        }
    }
    return error.UnsupportedConstruct;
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
        const source = try self.lowerExprWithHint(iter_node, iter_hint);
        if (self.recovering and source.ty == typeck.TY_ERROR) return try self.poisonVal();
        const iter = self.forIterator(source) catch |err| {
            if (err == error.UnsupportedConstruct) {
                const tok = a.nodes.items(.main_tok)[iter_node];
                const name = if (tok < self.lexed().tokens.len) self.tokSlice(tok) else "IntoIterator";
                self.noteError("UnsupportedIterator", name, iter_node, "cannot iterate over this value");
            }
            return err;
        };
        return self.consumeIterator(iter, .{ .body = .{ .pat = pat_node, .block = body_node } }, typeck.TY_VOID);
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
