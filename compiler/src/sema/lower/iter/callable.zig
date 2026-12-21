const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const SymId = root.SymId;
const ItemId = root.ItemId;
const FileId = root.FileId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const MonoFnSpec = root.MonoFnSpec;
const Val = root.Val;
const LocalBinding = root.LocalBinding;
const FnLowerer = root.FnLowerer;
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
    producer_id: ?usize = null,

    pub const Producer = struct {
        start: usize,
        end: usize,
        self_ty: TypeId,
        subst: typeck.TypeSubst,
    };

    pub fn enterProducer(call: IterCallable, lower: *FnLowerer, frame: *IteratorFrame) !void {
        const id = call.producer_id orelse return error.UnsupportedConstruct;
        const producer = lower.iterator_producers.items[id];
        frame.* = .{
            .file_id = lower.res.items.items(.file_id)[call.owner],
            .scope = lower.res.items.items(.scope)[call.owner],
            .item_id = call.owner,
            .self_ty = producer.self_ty,
            .subst = producer.subst,
        };
        try frame.locals.appendSlice(lower.gpa, lower.iterator_bindings.items[producer.start..producer.end]);
        frame.exchange(lower);
        lower.iterator_caller = frame;
    }

    pub fn leaveProducer(lower: *FnLowerer, frame: *IteratorFrame) void {
        frame.exchange(lower);
        frame.locals.deinit(lower.gpa);
        frame.local_glob_enums.deinit(lower.gpa);
        frame.use_aliases.deinit(lower.gpa);
        frame.slot_locals.deinit(lower.gpa);
    }

    pub fn invoke(call: IterCallable, lower: *FnLowerer, arg: ?Val, hint: TypeId) anyerror!Val {
        return call.invokeWithEnv(lower, arg, hint, call.environment);
    }

    pub fn invokeWithEnv(call: IterCallable, lower: *FnLowerer, arg: ?Val, hint: TypeId, env: ?Val) anyerror!Val {
        if (lower.item_id != call.owner) {
            // A returned adapter can outlive its producer's inline frame.
            // Keep its lexical bindings, never a pointer to the old stack frame.
            if (call.producer_id != null) {
                var frame: IteratorFrame = undefined;
                try call.enterProducer(lower, &frame);
                defer leaveProducer(lower, &frame);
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

pub fn iterCallable(self: *FnLowerer, node: NodeIndex) !IterCallable {
    var call: IterCallable = .{ .node = node, .macro_ast = self.macro_ast, .owner = self.item_id };
    if (self.iterator_caller != null) {
        const start = self.iterator_bindings.items.len;
        try self.iterator_bindings.appendSlice(self.gpa, self.locals.items);
        call.producer_id = self.iterator_producers.items.len;
        try self.iterator_producers.append(self.gpa, .{
            .start = start,
            .end = self.iterator_bindings.items.len,
            .self_ty = self.self_ty,
            .subst = self.subst,
        });
    }
    return call;
}
