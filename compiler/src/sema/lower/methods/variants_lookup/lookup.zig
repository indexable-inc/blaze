const emitGenericItemCallWithReceiver = @import("../../call/generic_call.zig").emitGenericItemCallWithReceiver;
const lowerArgument = @import("../../call.zig").lowerArgument;
const root = @import("../../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const SymId = root.SymId;
const TypeId = root.TypeId;
const Op = root.Op;
const NONE = root.NONE;
const Val = root.Val;
const FnLowerer = root.FnLowerer;

pub fn dispatch(self: *FnLowerer, method_call: @import("../dispatch.zig").Call, current: Val, deref_ty: TypeId, string: bool) anyerror!Val {
    var recv = current;
    const call_node = method_call.call_node;
    const recv_node = method_call.recv_node;
    const meth_name = method_call.meth_name;
    const hint_ty = method_call.hint_ty;
    const initial = method_call.initial;
    const depth = method_call.depth;
    const args = method_call.args;
    // Builtins have no nominal item. Match the resolver's Rust path head
    // before trying borrowed buffer methods (notably Vec<u8> -> [u8]).
    const builtin_owner = if (depth == 0 and deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .map_ty)
        try mapReceiverOwner(self, recv_node)
    else
        self.tctx.builtinOwner(deref_ty);
    var receiver_owner: SymId = .empty;
    if (builtin_owner) |owner_name| {
        const owner = try self.ws.interner.intern(self.gpa, owner_name);
        receiver_owner = owner;
        const method = try self.ws.interner.intern(self.gpa, meth_name);
        if (self.res.lookupMethodOrTraitDefault(owner, method)) |item|
            return emitGenericItemCallWithReceiver(self, item, deref_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
    }

    // The ABI borrows the buffer as the method's fat self pointer.
    if (deref_ty != typeck.TY_STR and (string or self.tctx.sliceElemType(recv.ty) == typeck.TY_U8 or
        (self.tctx.types.items(.tag)[deref_ty] == .vec_ty and self.bufferElem(deref_ty) == typeck.TY_U8)))
    {
        const owner = try self.ws.interner.intern(self.gpa, if (string) "str" else "[u8]");
        if (receiver_owner == .empty) receiver_owner = owner;
        const method = try self.ws.interner.intern(self.gpa, meth_name);
        if (self.res.lookupMethodOrTraitDefault(owner, method)) |item| {
            if (string) {
                var view = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
                return emitGenericItemCallWithReceiver(self, item, typeck.TY_STR, view, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
            }
            const target = try self.tctx.internSlice(self.gpa, typeck.TY_U8);
            return emitGenericItemCallWithReceiver(self, item, target, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
        }
    }

    if (!string and deref_ty != typeck.TY_STR and self.tctx.sliceElemType(recv.ty) != null) {
        if (self.ws.interner.lookup("slice")) |owner| {
            const method = try self.ws.interner.intern(self.gpa, meth_name);
            if (self.res.lookupMethodOrTraitDefault(owner, method)) |item|
                return emitGenericItemCallWithReceiver(self, item, deref_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
        }
    }

    if (self.ws.interner.lookup(meth_name)) |sym| {
        if (try @import("../../traits.zig").arrayMethod(self, deref_ty, null, sym)) |item|
            return emitGenericItemCallWithReceiver(self, item, deref_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
    }
    // 7. User-defined inherent method, trait impl method, inherited trait default method,
    //    OR blanket `impl<'a, M: Trait> Trait for &'a M` dispatch.
    if (self.tctx.structNameSym(deref_ty)) |owner_sym| {
        const meth_sym = try self.ws.interner.intern(self.gpa, meth_name);
        if (try self.lookupDotMethod(deref_ty, owner_sym, meth_sym)) |meth_item| {
            return emitGenericItemCallWithReceiver(self, meth_item, deref_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
        }
        if (args.len == 1 and method_call.op == .hash_one) {
            if (try @import("../hash_format.zig").hashOne(self, recv, args[0])) |value| return value;
        }
        if (try @import("../deref.zig").projectReceiver(self, deref_ty, meth_sym, recv_node, initial, recv, depth)) |next|
            return @import("../dispatch.zig").dispatch(self, method_call.project(next.value, next.place));
        if (args.len == 1 and method_call.op == .write_all)
            return self.emitWriterAll(recv, try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())), .bytes);
    } else {
        const method = try self.ws.interner.intern(self.gpa, meth_name);
        if (self.tctx.types.items(.tag)[deref_ty] == .generic_param) {
            const generic: SymId = @fromBackingInt(@intCast(self.tctx.types.items(.a)[deref_ty]));
            if (try self.boundPathMethod(generic, deref_ty, receiver_owner, method, .call)) |item| {
                if (self.takesReceiver(item))
                    return emitGenericItemCallWithReceiver(self, item, deref_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
            }
        }
        const local_iterator = self.iterators.contains(recv.val);
        if (self.lookupBlanketDefault(deref_ty, receiver_owner, method, local_iterator) orelse self.blanketMethod(deref_ty, method, null)) |item| {
            if (self.takesReceiver(item)) {
                // Generic Self can escape into a field. The local marker has no cursor storage.
                if (local_iterator) recv = try self.iteratorArgument(recv, typeck.TY_ERROR);
                return emitGenericItemCallWithReceiver(self, item, if (local_iterator) recv.ty else deref_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
            }
        }
    }

    // Fallback: ref-blanket impls `impl<T: Bound> Trait for &T` / `&mut T`
    // (e.g. `impl<T: AsRawFd> MmapAsRawDesc for &T`), checked after direct/builtin methods.
    if (self.ws.interner.lookup(meth_name)) |name| {
        var base_val = initial;
        if (base_val.kind == .agg_ptr and self.tctx.types.items(.tag)[base_val.ty] != .ref_imm and
            self.tctx.types.items(.tag)[base_val.ty] != .ref_mut)
        {
            const lsym = try self.localPathSym(recv_node);
            if (lsym != .empty) {
                if (self.lookupLocal(lsym)) |loc| {
                    const ltag = self.tctx.types.items(.tag)[loc.ty];
                    if ((ltag == .ref_imm or ltag == .ref_mut) and self.tctx.derefType(loc.ty) == base_val.ty) {
                        base_val = .{ .kind = .scalar, .ty = loc.ty, .val = base_val.val };
                    }
                }
            }
        }
        // An impl for &T may take self by value, borrowing a T place.
        if (base_val.ty == deref_ty and self.res.first_ref_impl[0] != null) {
            const borrowed = try self.tctx.internRef(self.gpa, deref_ty, false);
            if (self.lookupRefBlanketMethod(borrowed, name)) |item| {
                const view: Val = if (method_call.recv_lv) |place| .{ .kind = .scalar, .ty = borrowed, .val = place.ptr } else try self.referenceValue(base_val, false);
                return self.callRefBlanket(item, view, call_node, hint_ty);
            }
        }
        var ty = base_val.ty;
        while (self.tctx.types.items(.tag)[ty] == .ref_imm or self.tctx.types.items(.tag)[ty] == .ref_mut) {
            if (self.lookupRefBlanketMethod(ty, name)) |item| {
                var value = base_val;
                while (value.ty != ty) value = try self.emitLoadTyped(value.val, 0, self.tctx.derefType(value.ty));
                return self.callRefBlanket(item, value, call_node, hint_ty);
            }
            ty = self.tctx.derefType(ty);
        }
    }

    if (args.len == 1) {
        const primitive = self.tctx.isInt(deref_ty) or self.tctx.isFloat(deref_ty) or deref_ty == typeck.TY_BOOL or deref_ty == typeck.TY_CHAR;
        const eq = primitive and method_call.op == .eq;
        const partial = method_call.op == .partial_cmp;
        if (eq or partial or method_call.op == .cmp) {
            const hint = if (primitive) try self.tctx.internRef(self.gpa, deref_ty, false) else typeck.TY_ERROR;
            const rhs = try lowerArgument(self, args[0], hint) orelse return self.poisonVal();
            if (eq) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.emitGenericEq(recv, rhs) };
            return self.compareValues(recv, rhs, partial);
        }
    }
    const less = method_call.op == .lt or method_call.op == .le;
    const inclusive = method_call.op == .le or method_call.op == .ge;
    if (args.len == 1 and (less or method_call.op == .gt or method_call.op == .ge)) {
        // A user-defined order can differ from the order of the fields.
        if (self.tctx.structNameSym(deref_ty)) |owner| {
            inline for (.{ "PartialOrd", "Ord" }, .{ "partial_cmp", "cmp" }) |trait_name, method_name| {
                if (self.ws.interner.lookup(trait_name)) |trait| {
                    if (self.ws.interner.lookup(method_name)) |method| {
                        if (self.lookupTraitMethod(deref_ty, owner, trait, method)) |item| {
                            const partial = comptime std.mem.eql(u8, method_name, "partial_cmp");
                            const target = if (partial) try self.tctx.internOption(self.gpa, typeck.TY_ORDERING) else typeck.TY_ORDERING;
                            const order = try self.emitGenericItemCall(item, deref_ty, recv, args, null, target);
                            const code = if (partial) (try self.emitLoadTyped(order.val, 8, typeck.TY_ORDERING)).val else order.val;
                            const zero = try self.b.constU64(0);
                            const op: Op = if (inclusive) .cmp_le else .cmp_lt;
                            const yes = if (less) try self.b.cmp(op, code, zero) else try self.b.cmp(op, zero, code);
                            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (partial) try self.b.bitAnd(yes, try self.b.load64(order.val, 0)) else yes };
                        }
                    }
                }
            }
        }
        const rhs = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
        const order = if (less) try self.compareKeys(recv, rhs) else try self.compareKeys(rhs, recv);
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (inclusive) try self.b.bitOr(order.less, order.equal) else order.less };
    }

    if (args.len == 1 and method_call.op == .hash) {
        if (self.tctx.structNameSym(deref_ty)) |owner| {
            if (self.ws.interner.lookup("Hash")) |trait| {
                const method = try self.ws.interner.intern(self.gpa, meth_name);
                if (self.lookupTraitMethod(deref_ty, owner, trait, method)) |item|
                    return emitGenericItemCallWithReceiver(self, item, deref_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
            }
        }
        const hasher = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
        try @import("../../traits.zig").emitDerivedHash(self, recv, hasher, recv.ty);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    // Blanket ToString also covers built-in Display types such as ParseFloatError.
    if (args.len == 0 and method_call.op == .to_string)
        return @import("../dispatch.zig").displayString(self, recv);
    if (args.len == 1 and method_call.op == .fmt) {
        const dest = try self.loadThroughRefs((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
        if (dest.ty != try self.tctx.internString(self.gpa)) return error.UnsupportedConstruct;
        try self.formatValue(dest, recv, "");
        return @import("../../expr/format.zig").writerResult(self, dest);
    }

    if (args.len == 1 and (recv.kind == .agg_ptr or recv.kind == .slice or self.tctx.types.items(.tag)[deref_ty] == .enum_ty) and
        (method_call.op == .min or method_call.op == .max))
    {
        const rhs = (try lowerArgument(self, args[0], recv.ty) orelse return self.poisonVal());
        return self.selectExtremum(recv, rhs, method_call.op == .min);
    }

    if (method_call.op == .into and args.len == 0)
        return self.convertInto(recv, if (hint_ty == typeck.TY_ERROR) try self.traitBoundTarget(recv_node, recv.ty, .Into) else hint_ty);

    self.noteError("UnknownMethod", meth_name, call_node, "unknown method");
    if (self.opts.print_error) {
        std.debug.print("  -> unknown method: .{s} on type tag={s} (ty={d}) in {s}\n", .{ meth_name, if (deref_ty < self.tctx.types.len) @tagName(self.tctx.types.items(.tag)[deref_ty]) else "invalid", deref_ty, self.ws.interner.get(self.ws.files.items(.path)[self.file_id]) });
    }
    return error.UnknownFunction;
}

// Map families share a TypeId. Read the declaration in the enclosing
// function even when the use was parsed separately inside assert_eq!.
fn mapReceiverOwner(self: *FnLowerer, recv: root.NodeIndex) !?[]const u8 {
    const binding = try self.localPathSym(recv);
    if (binding == .empty or self.item_id == NONE or self.res.items.items(.file_id)[self.item_id] != self.file_id) return null;
    switch (self.res.items.items(.kind)[self.item_id]) {
        .fn_def, .method_def => {},
        else => return null,
    }
    const tree = &self.ws.files.items(.ast)[self.file_id];
    const info = tree.fnInfo(self.res.items.items(.ast_node)[self.item_id]);
    const none = root.parser.null_node;
    if (info.body == none) return null;
    const use = self.ast().nodes.items(.main_tok)[recv];
    const main = tree.nodes.items(.main_tok);
    const tags = tree.nodes.items(.tag);
    const lhs = tree.nodes.items(.lhs);
    const rhs = tree.nodes.items(.rhs);
    const name = self.ws.interner.get(binding);
    var annotation = none;
    var init = none;
    var i = info.body;
    while (i > 0) {
        i -= 1;
        if (main[i] <= main[info.body]) break;
        if (tags[i] != .stmt_let or main[i] >= use) continue;
        const decl = tree.letInfo(i);
        if (decl.pat == none or tags[decl.pat] != .pat_ident or !std.mem.eql(u8, self.tokSlice(main[decl.pat]), name)) continue;
        // A closing brace at the binding's own depth ends its scope.
        var nested: usize = 0;
        for (self.lexed().tokens.items(.tag)[main[i]..use]) |token| {
            if (token == .l_brace) nested += 1;
            if (token == .r_brace) {
                if (nested == 0) break;
                nested -= 1;
            }
        } else {
            annotation = decl.ty;
            init = decl.init_expr;
            break;
        }
    }
    if (annotation == none and init == none) {
        for (info.params) |param| {
            const pat = lhs[param];
            if (pat != none and tags[pat] == .pat_ident and std.mem.eql(u8, self.tokSlice(main[pat]), name)) {
                annotation = rhs[param];
                break;
            }
        }
    }
    while (annotation != none and tags[annotation] == .ty_ref) annotation = lhs[annotation];
    const node = if (annotation != none and tags[annotation] == .ty_path)
        annotation
    else if (init != none and tags[init] == .expr_call and tags[lhs[init]] == .expr_path)
        lhs[init]
    else
        return null;
    const path = self.collectPathSegments(lhs[node], rhs[node]);
    const offset: usize = if (node == annotation) 1 else 2;
    if (path.len < offset) return null;
    const family = self.tokSlice(path.toks[path.len - offset]);
    return if (std.mem.eql(u8, family, "HashMap") or std.mem.eql(u8, family, "BTreeMap")) family else null;
}
