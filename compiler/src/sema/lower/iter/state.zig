const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const VarId = root.VarId;
const NONE = root.NONE;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const IterCallable = @import("callable.zig").IterCallable;

pub const IterMode = union(enum) {
    char_indices,
    whitespace,
    elements,
    chunks: struct { width: ValueId, exact: bool },
    windows: ValueId,
    split: struct { pattern: ?Val = null, pred: IterCallable, delimiter: ?ValueId = null, done: VarId, remaining: ?VarId = null, kind: enum { plain, lines, terminator, inclusive, match_indices, matches }, started: ?VarId = null, yield_path_buf: bool = false },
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
        // SSA bindings belong to the parent. Capture their values there and
        // carry only lexical type information into the boxed iterator helper.
        var frame: FnLowerer.IteratorFrame = undefined;
        const returned = parent.item_id != call.owner;
        if (returned) try call.enterProducer(parent, &frame);
        defer if (returned) IterCallable.leaveProducer(parent, &frame);
        call.producer_id = null;
        if (returned) {
            call.producer_id = s.child.iterator_producers.items.len;
            try s.child.iterator_producers.append(parent.gpa, .{ .start = 0, .end = 0, .self_ty = parent.self_ty, .subst = parent.subst });
        }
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
        if (spec.builtin == .none) {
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
        spec.end = if (spec.builtin != .custom) try s.counter(spec.end) else try s.child.iteratorCounter();
        if (spec.cycle) spec.cycle_start = try s.word(spec.cycle_start);
        spec.last = try s.adapters(spec.last);
    }
};

fn canReify(self: *FnLowerer, spec: IterSpec) bool {
    if (spec.flat_map != null or spec.set_op != null or spec.mode != .elements) return false;
    switch (spec.builtin) {
        .chain, .local_peek, .buf_lines, .path_ancestors => return false,
        .none, .custom, .chars, .char_indices, .peekable, .directory, .dyn_iter, .argv, .causes, .repeat, .repeat_with, .from_fn => {},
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
        custom: ItemId,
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
    flat_map: ?FlatMap = null,

    const FlatMap = struct { mapper: ?IterCallable, data: VarId };

    /// Select one polling strategy before lowering the adapter chain.
    /// Keep this derived: cloning and reification replace cursor operands.
    pub const Source = union(enum) {
        flat: FlatMap,
        indexed: IterMode,
        ancestors,
        repeat,
        repeat_with: IterCallable,
        from_fn,
        poll,
    };

    pub fn producer(spec: *const IterSpec) Source {
        if (spec.flat_map) |flat| return .{ .flat = flat };
        return switch (spec.builtin) {
            .none => .{ .indexed = spec.mode },
            .path_ancestors => .ancestors,
            .repeat => .repeat,
            .repeat_with => |callable| .{ .repeat_with = callable },
            .from_fn => .from_fn,
            .custom, .chars, .char_indices, .peekable, .local_peek, .directory, .dyn_iter, .argv, .causes, .chain, .buf_lines => .poll,
        };
    }

    pub fn indexedElements(spec: *const IterSpec) bool {
        return spec.producer() == .indexed and spec.mode == .elements;
    }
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
    body: struct { loop_tok: u32, pat: NodeIndex, block: NodeIndex, first_cursor: VarId, exit: ?root.BlockId = null },
};
