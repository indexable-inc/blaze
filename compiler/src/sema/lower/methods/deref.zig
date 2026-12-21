const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const SymId = root.SymId;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const resolveFnSpec = root.resolveFnSpec;
const FnLowerer = root.FnLowerer;
const LvalueAddr = FnLowerer.LvalueAddr;
const hashState = @import("hash_format.zig").hashState;
const randomConstructor = @import("hash_format.zig").randomConstructor;
const hashMethod = @import("hash_format.zig").hashMethod;

// One explicit star consumes exactly one layer. In particular, a
// reference to a wrapper must not dispatch to the wrapper's impl.
pub fn overloadedDeref(self: *FnLowerer, operand: Val, mutable: bool) anyerror!?Val {
    if (operand.ty >= self.tctx.types.len) return null;
    if (self.tctx.isManuallyDrop(operand.ty)) {
        const inner = self.tctx.types.items(.a)[operand.ty];
        return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner, mutable), .val = operand.val };
    }
    switch (self.tctx.types.items(.tag)[operand.ty]) {
        .struct_ty, .enum_ty => {
            const method = try self.derefMethod(operand.ty, mutable) orelse return error.UnsupportedConstruct;
            return try self.projectDeref(method, operand.ty, operand, mutable);
        },
        else => return null,
    }
}

pub fn derefPlace(self: *FnLowerer, pv: Val) anyerror!LvalueAddr {
    if (self.tctx.isDstRef(pv.ty) or self.tctx.isFatSlice(pv.ty)) {
        if (pv.kind != .slice) return error.UnsupportedConstruct;
        const inner = if (pv.ty == typeck.TY_SLICE_U8)
            try self.tctx.internSlice(self.gpa, typeck.TY_U8)
        else
            self.tctx.derefType(pv.ty);
        return .{ .ptr = pv.val, .ty = inner, .tail_len = pv.len };
    }
    if (pv.kind == .dyn_obj) {
        const pair = try self.referenceValue(pv, false);
        return .{ .ptr = pair.val, .ty = self.tctx.derefType(pv.ty) };
    }
    return .{
        .ptr = try self.toScalar(pv),
        .ty = self.tctx.derefType(pv.ty),
        .deref_string = pv.kind == .agg_ptr and self.tctx.types.items(.tag)[pv.ty] == .string_ty,
    };
}

pub fn pointerDerefView(self: *FnLowerer, ty: TypeId, mutable: bool) !?TypeId {
    switch (self.tctx.types.items(.tag)[ty]) {
        .box_ty => if (mutable and self.tctx.types.items(.b)[ty] == 1) return error.UnsupportedConstruct,
        .ref_imm => if (mutable) return error.UnsupportedConstruct,
        .ref_mut => {},
        else => return null,
    }
    return try self.tctx.internRef(self.gpa, self.tctx.derefType(ty), mutable);
}

pub fn derefPayload(self: *FnLowerer, ptr: ValueId, ty: TypeId, mutable: bool) anyerror!Val {
    if (try self.pointerDerefView(ty, mutable)) |target| return self.emitLoadTyped(ptr, 0, target);
    const tag = self.tctx.types.items(.tag)[ty];
    const recv = Val{ .kind = .agg_ptr, .ty = ty, .val = ptr };
    switch (tag) {
        .string_ty, .vec_ty, .cow_ty => {
            if (mutable and tag == .cow_ty) return error.UnsupportedConstruct;
            var view = try self.coerceToByteSlice(recv);
            if (tag == .string_ty) {
                view.ty = if (ty == try self.pathBufType())
                    try self.tctx.internPathRef(self.gpa, mutable)
                else
                    try self.tctx.internRef(self.gpa, typeck.TY_STR, mutable);
            } else if (mutable) {
                view.ty = try self.mutableSliceRef(view.ty);
            }
            return view;
        },
        .struct_ty, .enum_ty => {
            // Network values have a concrete layout at construction, but
            // signatures name the same payload through a generic parameter.
            if (self.tctx.structNameSym(ty)) |sym| {
                const name = self.ws.interner.get(sym);
                if (std.mem.startsWith(u8, name, "$net::")) {
                    const owner = try self.ws.interner.intern(self.gpa, name["$net::".len..]);
                    const param = try self.tctx.internGenericParam(self.gpa, owner);
                    return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, param, mutable), .val = ptr };
                }
            }
            const method = try self.derefMethod(ty, mutable) orelse return error.UnsupportedConstruct;
            return self.projectDeref(method, ty, recv, mutable);
        },
        else => return error.UnsupportedConstruct,
    }
}

pub fn loadThroughRefs(self: *FnLowerer, arg: Val) !Val {
    var v = arg;
    while (v.kind == .scalar and self.tctx.derefType(v.ty) != v.ty)
        v = try self.emitLoadTyped(v.val, 0, self.tctx.derefType(v.ty));
    return v;
}

const registry = @import("../call/registry.zig");
const Op = registry.Op;

// These hints precede resolution: only the operation and argument count
// are known until we have evaluated the receiver.
const Hint = enum {
    bytes,
    unwrap,
    unwrap_with,
    try_into,
    boxed_slice,
    option,
    flatten,
    map,
    map_err,
    or_else,
    context,
    ok_or,
    into_iter,
    ok,
    concat,
};

const receiver_hints = blk: {
    var table: std.EnumArray(Op, ?Hint) = .initFill(null);
    table.set(.as_bstr, .bytes);
    for ([_]Op{ .unwrap, .unwrap_unchecked }) |op| table.set(op, .unwrap);
    for ([_]Op{ .expect, .unwrap_or, .unwrap_or_else }) |op| table.set(op, .unwrap_with);
    table.set(.try_into, .try_into);
    table.set(.into_boxed_slice, .boxed_slice);
    for ([_]Op{ .@"or", .xor, .filter, .inspect }) |op| table.set(op, .option);
    table.set(.flatten, .flatten);
    table.set(.map, .map);
    table.set(.map_err, .map_err);
    table.set(.or_else, .or_else);
    for ([_]Op{ .context, .with_context }) |op| table.set(op, .context);
    for ([_]Op{ .ok_or, .ok_or_else }) |op| table.set(op, .ok_or);
    table.set(.into_iter, .into_iter);
    table.set(.ok, .ok);
    table.set(.concat, .concat);
    break :blk table;
};

fn receiverHint(self: *FnLowerer, op: ?Op, node: NodeIndex, args: []const NodeIndex, hint: TypeId) anyerror!TypeId {
    const rule = receiver_hints.get(op orelse return typeck.TY_ERROR) orelse return typeck.TY_ERROR;
    const tc = self.tctx;
    const tag: ?typeck.TypeTag = if (hint < tc.types.len) tc.types.items(.tag)[hint] else null;
    const ok = if (tag == .result_ty) tc.types.items(.a)[hint] else hint;
    switch (rule) {
        .bytes => if (args.len == 0 and self.ast().nodes.items(.tag)[node] == .expr_array) return typeck.TY_SLICE_U8,
        .unwrap, .unwrap_with => if (args.len == @as(usize, @intFromBool(rule == .unwrap_with)) and hint != typeck.TY_ERROR)
            return tc.internResult(self.gpa, hint, typeck.TY_I64),
        .try_into => {
            // Box<[T; N]> fixes the element width before vec![0; n] allocates.
            if (args.len != 0 or tag == null or ok >= tc.types.len or tc.types.items(.tag)[ok] != .box_ty or tc.types.items(.b)[ok] != 0) return typeck.TY_ERROR;
            const array = tc.derefType(ok);
            if (tc.types.items(.tag)[array] == .array)
                return tc.internBox(self.gpa, try tc.internSlice(self.gpa, tc.types.items(.a)[array]));
        },
        .boxed_slice => if (args.len == 0) {
            const elem = tc.sliceElemType(hint) orelse return typeck.TY_ERROR;
            return tc.internVec(self.gpa, elem);
        },
        .option => if (tag == .option_ty) return hint,
        .flatten => if (args.len == 0 and tag == .option_ty) return tc.internOption(self.gpa, hint),
        .map => if (args.len == 1) {
            // Only the callback input constrains the receiver.
            const input = try self.mapInputHint(args[0]);
            if (input == typeck.TY_ERROR) return typeck.TY_ERROR;
            if (tag == .option_ty) return tc.internOption(self.gpa, input);
            return tc.internResult(self.gpa, input, typeck.TY_ERROR);
        },
        .map_err, .or_else => if (args.len == 1 and hint != typeck.TY_ERROR) {
            if (rule == .or_else and tag == .option_ty) return hint;
            return tc.internResult(self.gpa, ok, typeck.TY_ERROR);
        },
        .context => if (args.len == 1 and tag == .result_ty) return tc.internResult(self.gpa, ok, typeck.TY_ERROR),
        .ok_or => if (args.len == 1 and tag == .result_ty) return tc.internOption(self.gpa, ok),
        .into_iter => if (args.len == 0 and tag == .vec_ty and tc.types.items(.b)[hint] == 1)
            return tc.internVec(self.gpa, tc.types.items(.a)[hint]),
        .ok => if (args.len == 0 and tag == .option_ty)
            return tc.internResult(self.gpa, tc.types.items(.a)[hint], typeck.TY_I64),
        .concat => if (args.len == 0) {
            const elem = tc.sliceElemType(hint) orelse return typeck.TY_ERROR;
            const inner = try tc.internRef(self.gpa, try tc.internSlice(self.gpa, elem), false);
            return tc.internSlice(self.gpa, inner);
        },
    }
    return typeck.TY_ERROR;
}

pub fn lowerMethodCall(self: *FnLowerer, call_node: NodeIndex, name_tok: u32, recv_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    const meth_name = self.tokSlice(name_tok);
    const op = registry.operation(meth_name);
    const args = self.ast().methodCallArgs(call_node);
    if (try self.collectionEntry(recv_node, meth_name, args)) |result| return result;
    if (args.len == 0 and op == .build_hasher and randomConstructor(self, recv_node))
        return hashState(self, false, null);

    const recv_hint = try receiverHint(self, op, recv_node, args, hint_ty);
    // A clone borrows its receiver. Lvalue lookup can already dereference
    // a boxed local, losing the distinction between Box<T>, Arc<T> and T.
    const cloning = args.len == 0 and op == .clone;
    // A status-only temporary is dropped immediately after the probe.
    const saved_probe = self.lock_probe;
    defer self.lock_probe = saved_probe;
    if (args.len == 0 and (op == .is_ok or op == .is_err))
        self.lock_probe = recv_node;
    // Into consumes the original value. Projecting a local &[T; N] to
    // its array place would discard the reference needed by From<&H>.
    const into = args.len == 0 and op == .into;
    const as_mut = args.len == 0 and op == .as_mut;
    var recv_lv = if (cloning or ((into or as_mut) and try self.localPathSym(recv_node) != .empty))
        null
    else
        try self.lowerPlaceAddr(recv_node, .receiver);
    if (recv_lv) |*place| {
        if (self.ast().nodes.items(.tag)[recv_node] == .expr_field and
            (place.ty == typeck.TY_ERROR or (self.tctx.types.items(.tag)[place.ty] == .generic_param and
                self.tctx.types.items(.a)[place.ty] == (self.ws.interner.lookup("NonNull") orelse SymId.empty).index())))
            place.ty = try qualifiedFieldType(self, recv_node, place.ty) orelse place.ty;
    }
    const recv: Val = if (recv_lv) |lv| blk: {
        if (lv.tail_len != null) break :blk try self.borrowUnsizedPlace(lv, as_mut);
        if (self.tctx.isAggregate(lv.ty)) {
            break :blk Val{ .kind = .agg_ptr, .ty = lv.ty, .val = lv.ptr };
        }
        // The field projection already evaluated its base and index.
        if (self.ast().nodes.items(.tag)[recv_node] == .expr_field)
            break :blk try self.emitLoadTyped(lv.ptr, 0, lv.ty);
        break :blk try self.lowerExprWithHint(recv_node, recv_hint);
    } else try self.lowerExprWithHint(recv_node, recv_hint);
    if (self.recovering and recv.ty == typeck.TY_ERROR) return self.poisonVal();
    if (std.mem.startsWith(u8, meth_name, "write") or op == .finish or op == .build_hasher)
        if (try hashMethod(self, recv, meth_name, args)) |value| return value;
    const target = if (hint_ty == typeck.TY_ERROR and (as_mut or (args.len == 0 and op == .as_ref)))
        try self.traitBoundTarget(recv_node, recv.ty, if (as_mut) .AsMut else .AsRef)
    else
        hint_ty;
    const result = try @import("dispatch.zig").dispatch(self, .{
        .call_node = call_node,
        .recv_node = recv_node,
        .meth_name = meth_name,
        .hint_ty = target,
        .initial = recv,
        .recv_lv = recv_lv,
        .depth = 0,
        .args = args,
        .op = op,
    });
    if (into) try self.consumeLocal(recv_node, .move);
    // A borrowed write on an owned temporary must release the pipe before
    // the next statement can wait for the child to read EOF.
    if (recv_lv == null and self.tctx.hostType(.ChildStdin) == recv.ty and
        (op == .write_all or op == .write or op == .flush))
        try self.dropValue(recv);
    return result;
}

pub fn derefMethod(self: *FnLowerer, ty: TypeId, mutable: bool) !?ItemId {
    const owner = self.tctx.structNameSym(ty) orelse return null;
    const name = try self.ws.interner.intern(self.gpa, if (mutable) "deref_mut" else "deref");
    const trait_name = try self.ws.interner.intern(self.gpa, if (mutable) "DerefMut" else "Deref");
    return self.lookupTraitMethod(ty, owner, trait_name, name);
}

pub fn projectDeref(self: *FnLowerer, method: ItemId, ty: TypeId, recv: Val, mutable: bool) anyerror!Val {
    const projected = try self.emitGenericItemCall(method, ty, recv, &.{}, null, typeck.TY_ERROR);
    // &[u8] is interned as a primitive, unlike &str and other &[T].
    if (!mutable and projected.ty == typeck.TY_SLICE_U8 and projected.kind == .slice) return projected;
    const expected: typeck.TypeTag = if (mutable) .ref_mut else .ref_imm;
    if (self.tctx.types.items(.tag)[projected.ty] != expected) return error.UnsupportedConstruct;
    return projected;
}

// Inspect signatures before emitting any calls. A mutable method at the
// end of a chain needs a mutable borrow at every preceding projection.
pub fn needsMutableTarget(self: *FnLowerer, first: TypeId, name: SymId) !bool {
    var ty = first;
    for (0..max_projections) |_| {
        const method = try self.derefMethod(ty, false) orelse break;
        const spec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, method, ty, @splat(typeck.TY_ERROR), @splat(0), false);
        ty = self.tctx.derefAll(spec.ret_ty);
        const owner = self.tctx.structNameSym(ty) orelse break;
        if (try self.lookupDotMethod(ty, owner, name)) |item| {
            const target = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, item, ty, @splat(typeck.TY_ERROR), @splat(0), false);
            return target.param_len != 0 and target.params[0].is_self and self.tctx.types.items(.tag)[target.params[0].ty] == .ref_mut;
        }
    }
    const op = registry.operation(self.ws.interner.get(name)) orelse return false;
    return mutable_methods.contains(op);
}

// Builtins without a resolvable method signature.
const mutable_methods = std.EnumSet(Op).initMany(&.{
    .push,
    .push_str,
    .pop,
    .clear,
    .truncate,
    .extend,
    .extend_from_slice,
    .insert,
    .replace,
    .get_or_insert,
    .get_or_insert_with,
    .get_or_insert_default,
    .remove,
    .swap_remove,
    .sort,
    .sort_by,
    .sort_by_key,
    .sort_unstable,
    .split_off,
    .splice,
    .retain_mut,
    .dedup,
    .dedup_by,
    .dedup_by_key,
    .reverse,
    .swap,
    .drain,
    .retain,
    .resize,
    .resize_with,
    .append,
    .reserve,
    .reserve_exact,
    .shrink_to_fit,
    .shrink_to,
    .copy_within,
    .copy_from_slice,
    .fill,
    .fill_with,
    .write,
    .write_all,
    .write_fmt,
    .flush,
    .read,
    .read_exact,
    .read_to_end,
    .read_to_string,
    .next,
    .next_back,
    .iter_mut,
    .as_mut,
    .as_mut_slice,
    .as_mut_ptr,
    .spare_capacity_mut,
    .get_mut,
    .first_mut,
    .last_mut,
    .entry,
    .try_reserve,
    .try_reserve_exact,
    .pop_first,
    .replace_range,
    .each_mut,
});

const Receiver = struct {
    value: Val,
    place: ?LvalueAddr,
};

const max_projections = 8;

pub fn projectReceiver(self: *FnLowerer, ty: TypeId, name: SymId, node: NodeIndex, initial: Val, recv: Val, depth: usize) anyerror!?Receiver {
    const shared = try self.derefMethod(ty, false) orelse return null;
    if (depth == max_projections) return error.UnsupportedConstruct;
    // The first projection determines the borrow for the whole chain.
    const mutable = if (depth == 0)
        try self.needsMutableTarget(ty, name)
    else
        self.tctx.types.items(.tag)[initial.ty] == .ref_mut;
    const method = if (mutable) blk: {
        // Place lowering already strips one reference from locals.
        var source = initial.ty;
        if (depth == 0) {
            const sym = try self.localPathSym(node);
            if (sym != .empty) {
                if (self.lookupLocal(sym)) |local| source = local.ty;
            }
        }
        try self.requireMutablePath(source, ty);
        break :blk try self.derefMethod(ty, true) orelse return error.UnsupportedConstruct;
    } else shared;
    const value = try self.projectDeref(method, ty, recv, mutable);
    const inner = self.tctx.derefType(value.ty);
    return .{
        .value = value,
        .place = if (value.kind == .scalar and inner != value.ty)
            .{ .ptr = value.val, .ty = inner }
        else
            null,
    };
}

pub fn callRefBlanket(self: *FnLowerer, item: ItemId, recv: Val, call_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    const tree = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[item]];
    const pattern = tree.implInfo(self.res.items.items(.impl_node)[item]).self_ty;
    var value = recv;
    if (tree.nodes.items(.rhs)[pattern] == 0 and self.tctx.types.items(.tag)[recv.ty] == .ref_mut)
        value.ty = try self.tctx.internRef(self.gpa, self.tctx.derefType(recv.ty), false);
    return self.emitGenericItemCall(item, value.ty, value, self.ast().methodCallArgs(call_node), self.ast().method_turbofish.get(call_node), hint_ty);
}

// A local module can shadow a standard root (e.g. core::State). Type
// lowering skips scoped lookup for those paths. Retry in the declaring
// scope before loading the receiver, retaining the existing field offset.
fn qualifiedFieldType(self: *FnLowerer, node: NodeIndex, original: TypeId) !?TypeId {
    const base = try self.localPathSym(self.ast().nodes.items(.lhs)[node]);
    if (base == .empty) return null;
    const local = self.lookupLocal(base) orelse return null;
    const owner = @import("resolve_method/mod.zig").receiverItem(self.tctx, local.ty);
    if (owner == root.NONE or self.res.items.items(.kind)[owner] != .struct_def) return null;
    const file = self.res.items.items(.file_id)[owner];
    const decl = self.res.items.items(.ast_node)[owner];
    const ast = &self.ws.files.items(.ast)[file];
    const src = self.ws.files.items(.src)[file];
    const lex = &self.ws.files.items(.lexed)[file];
    const field = self.tokSlice(self.ast().nodes.items(.main_tok)[node]);
    const lhs = ast.nodes.items(.lhs);
    const rhs = ast.nodes.items(.rhs);
    for (ast.extra_data.items[lhs[decl]..rhs[decl]]) |f| {
        if (ast.cfg_disabled_nodes.contains(f) or lhs[f] == root.parser.null_node) continue;
        if (!std.mem.eql(u8, field, root.resolve.tokText(src, lex, lhs[f]))) continue;
        const path = rhs[f];
        if (path == root.parser.null_node or ast.nodes.items(.tag)[path] != .ty_path) return null;
        const first = lhs[path];
        // Standard paths without a loaded declaration can retain only the
        // generic head. Recover the pointee in the declaring struct's scope.
        const end = rhs[path];
        const scope = self.res.items.items(.scope)[owner];
        const tags = lex.tokens.items(.tag);
        if (end >= first + 4 and tags[end - 1] == .gt) {
            var head = first;
            while (head + 2 < end and tags[head + 1] == .colon_colon) head += 2;
            if (head + 3 < end and tags[head + 1] == .lt) {
                const sym = self.ws.interner.lookup(root.resolve.tokText(src, lex, head)) orelse return null;
                const name = if (head == first) blk: {
                    if (self.res.lookupBuiltinAlias(scope, sym)) |alias| break :blk alias.name;
                    if (original == typeck.TY_ERROR) return null;
                    break :blk sym;
                } else blk: {
                    const prefix = root.resolve.tokText(src, lex, first);
                    if (head != first + 4 or !(std.mem.eql(u8, prefix, "core") or std.mem.eql(u8, prefix, "std")) or
                        !std.mem.eql(u8, root.resolve.tokText(src, lex, first + 2), "ptr")) return null;
                    break :blk sym;
                };
                if (std.mem.eql(u8, self.ws.interner.get(name), "NonNull")) {
                    var subst = (self.tctx.nominalSubst(self.tctx.derefAll(local.ty)) orelse return null).*;
                    subst.scope = scope;
                    const elem = try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, file, head + 2, end - 1, &subst);
                    if (elem == typeck.TY_ERROR) return null;
                    const ptr = try self.tctx.internPtr(self.gpa, elem, false);
                    const slot = self.tctx.layoutOf(original);
                    const actual = self.tctx.layoutOf(ptr);
                    if (slot.size != actual.size or slot.@"align" != actual.@"align") return null;
                    return try nonNullWrapper(self, name, ptr);
                }
            }
        }
        if (original != typeck.TY_ERROR or end < first + 3) return null;
        const head = rhs[path] - 1;
        const name = self.ws.interner.lookup(root.resolve.tokText(src, lex, head)) orelse return null;
        const item = self.res.pathType(self.ws, file, scope, first, head, name, null) orelse return null;
        const ty = self.tctx.item_to_type.get(item) orelse return null;
        const slot = self.tctx.layoutOf(typeck.TY_ERROR);
        const actual = self.tctx.layoutOf(ty);
        if (actual.size > slot.size or actual.@"align" > slot.@"align") return null;
        return ty;
    }
    return null;
}

pub fn nonNullWrapper(self: *FnLowerer, name: SymId, ptr: TypeId) !TypeId {
    const field = try self.ws.interner.intern(self.gpa, "pointer");
    return self.tctx.createAnonStruct(self.gpa, name, &.{field}, &.{ptr});
}

// A let-bound raw cast can acquire its pointee from a tuple or Result tuple
// return. Follow the actual binding and tuple position, never a matching
// pointer somewhere else in the signature.
pub fn returnedCastTarget(self: *FnLowerer, call: NodeIndex) !TypeId {
    const a = self.ast();
    const init = self.lock_binding;
    var ret = self.abi.ret_ty;
    if (init >= a.nodes.len or ret >= self.tctx.types.len) return typeck.TY_ERROR;
    const result = self.tctx.types.items(.tag)[ret] == .result_ty;
    if (result) ret = self.tctx.types.items(.a)[ret];
    if (self.tctx.types.items(.tag)[ret] != .tuple) return typeck.TY_ERROR;
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    var value = init;
    if (tags[init] == .expr_unsafe_block) {
        const body = lhs[init];
        if (rhs[body] != lhs[body] + 1) return typeck.TY_ERROR;
        const stmt = a.extra_data.items[lhs[body]];
        if (tags[stmt] != .stmt_expr) return typeck.TY_ERROR;
        value = lhs[stmt];
    }
    // Unlike slice constructors, a reborrow lowers the star's operand
    // without passing the expected type of the enclosing reference.
    const reborrow = value != call;
    if (reborrow) {
        if (tags[value] != .expr_unary) return typeck.TY_ERROR;
        const tokens = self.lexed().tokens.items(.tag);
        const main = a.nodes.items(.main_tok);
        const star = lhs[value];
        if (tokens[main[value]] != .amp or tags[star] != .expr_unary or tokens[main[star]] != .star or lhs[star] != call) return typeck.TY_ERROR;
    }
    if (self.macro_ast != null or self.item_id >= self.res.items.len or self.res.items.items(.file_id)[self.item_id] != self.file_id) return typeck.TY_ERROR;
    const kind = self.res.items.items(.kind)[self.item_id];
    if (kind != .fn_def and kind != .method_def) return typeck.TY_ERROR;
    const function_body = a.fnInfo(self.res.items.items(.ast_node)[self.item_id]).body;
    if (function_body >= tags.len or tags[function_body] != .expr_block) return typeck.TY_ERROR;
    if (self.closure_body != root.parser.null_node) return typeck.TY_ERROR;

    const binding = init + 1;
    if (binding >= tags.len or tags[binding] != .stmt_let) return typeck.TY_ERROR;
    const info = a.letInfo(binding);
    if (info.init_expr != init or (tags[info.pat] != .pat_ident and tags[info.pat] != .pat_path)) return typeck.TY_ERROR;
    const sym = try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, info.pat);
    if (sym == .empty) return typeck.TY_ERROR;

    // Nodes are postorder. Stop at the enclosing block or a nested scope.
    var block = binding + 1;
    while (block < tags.len and tags[block] != .expr_block) : (block += 1) {}
    if (block == tags.len) return typeck.TY_ERROR;
    const stmts = a.extra_data.items[lhs[block]..rhs[block]];
    const index = std.mem.indexOfScalar(NodeIndex, stmts, binding) orelse return typeck.TY_ERROR;
    for (stmts[index + 1 ..]) |stmt| {
        if (tags[stmt] == .stmt_let) {
            const next = a.letInfo(stmt);
            if ((tags[next.pat] != .pat_ident and tags[next.pat] != .pat_path) or try typeck.extractPatNameInAst(a, self.gpa, self.ws, self.file_id, next.pat) == sym) break;
            continue;
        }
        if (tags[stmt] != .stmt_expr_semi and tags[stmt] != .stmt_expr) break;
        const expr = lhs[stmt];
        var tuple = if (tags[expr] == .expr_return) lhs[expr] else if (block == function_body and tags[stmt] == .stmt_expr and stmt == stmts[stmts.len - 1]) expr else break;
        if (result) {
            if (tuple >= tags.len or tags[tuple] != .expr_call or tags[lhs[tuple]] != .expr_path) break;
            const path = self.collectPathSegments(lhs[lhs[tuple]], rhs[lhs[tuple]]);
            const args = a.callArgs(tuple);
            if (path.len == 0 or !std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "Ok") or args.len != 1) break;
            tuple = args[0];
        }
        if (tuple >= tags.len or tags[tuple] != .expr_tuple) break;
        for (a.extra_data.items[lhs[tuple]..rhs[tuple]], 0..) |field, i| {
            if (try self.localPathSym(field) != sym) continue;
            const expected = self.tupleField(ret, @intCast(i)) orelse break;
            if (reborrow) {
                const tag = self.tctx.types.items(.tag)[expected.ty];
                if (tag != .ref_imm and tag != .ref_mut) break;
            } else if (!root.isRawPointer(self.tctx, expected.ty)) break;
            return self.tctx.derefType(expected.ty);
        }
        break;
    }
    return typeck.TY_ERROR;
}
