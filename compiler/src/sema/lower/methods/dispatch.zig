const registry = @import("../call/registry.zig");
const emitGenericItemCallWithReceiver = @import("../call/generic_call.zig").emitGenericItemCallWithReceiver;
const lowerArgument = @import("../call.zig").lowerArgument;
const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const SymId = root.SymId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const Val = root.Val;
const isPairType = root.isPairType;
const ensureValidateUtf8Fn = root.ensureValidateUtf8Fn;
const FnLowerer = root.FnLowerer;
const LvalueAddr = FnLowerer.LvalueAddr;
const WriterOp = FnLowerer.WriterOp;
const PointerMath = FnLowerer.PointerMath;
const pointerOp = FnLowerer.pointerOp;
const literalAddressType = @import("hash_format.zig").literalAddressType;
const readExact = @import("io.zig").readExact;

pub const Call = struct {
    call_node: NodeIndex,
    recv_node: NodeIndex,
    meth_name: []const u8,
    hint_ty: TypeId,
    initial: Val,
    recv_lv: ?LvalueAddr,
    depth: usize,
    args: []const NodeIndex,
    op: ?registry.Op,

    pub fn project(call: Call, value: Val, place: ?LvalueAddr) Call {
        var next = call;
        next.initial = value;
        next.recv_lv = place;
        next.depth += 1;
        return next;
    }
};

pub fn dispatchMethod(self: *FnLowerer, call_node: NodeIndex, recv_node: NodeIndex, meth_name: []const u8, hint_ty: TypeId, initial: Val, recv_lv: ?LvalueAddr, depth: usize) anyerror!Val {
    return dispatch(self, .{
        .call_node = call_node,
        .recv_node = recv_node,
        .meth_name = meth_name,
        .hint_ty = hint_ty,
        .initial = initial,
        .recv_lv = recv_lv,
        .depth = depth,
        .args = self.ast().methodCallArgs(call_node),
        .op = registry.operation(meth_name),
    });
}

pub fn dispatch(self: *FnLowerer, context: Call) anyerror!Val {
    const call_node = context.call_node;
    const recv_node = context.recv_node;
    const meth_name = context.meth_name;
    const hint_ty = context.hint_ty;
    const initial = context.initial;
    const recv_lv = context.recv_lv;
    const args = context.args;
    const operation = context.op;
    if (self.recovering and initial.ty == typeck.TY_ERROR) return self.poisonVal();
    if (context.depth == 0 and self.ast().nodes.items(.tag)[recv_node] == .expr_call) try self.consumeLocal(recv_node, .move);
    const cloning = args.len == 0 and operation == .clone;
    var recv = initial;
    // A generic impl can forward its receiver to another inherent method
    // (including from Drop). Dispatch on the instantiated Self.
    if (self.subst.len != 0 and @import("../call/inference.zig").typeHasParam(self.tctx, recv.ty))
        recv.ty = try self.tctx.substituteType(self.gpa, recv.ty, &self.subst);
    // The declared bound wins over inherent methods of the eventual
    // substitution. Keep the parameter identity even if T and U coincide.
    if (context.depth == 0 and self.subst.len != 0 and !self.iterators.contains(recv.val)) {
        if (self.lookupLocal(try self.localPathSym(recv_node))) |binding| {
            if (binding.generic != .empty) {
                const ty = self.subst.lookup(binding.generic) orelse return error.UnsupportedConstruct;
                const name = try self.ws.interner.intern(self.gpa, meth_name);
                if (try self.boundPathMethod(binding.generic, ty, self.concreteOwner(ty, .empty), name, .call)) |item| {
                    if (self.takesReceiver(item))
                        return emitGenericItemCallWithReceiver(self, item, ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
                }
            }
        }
    }
    // Unsuffixed range bindings initially carry u64. Only a method whose
    // declared result is Self can inherit its receiver width from context.
    if (recv.ty == typeck.TY_U64 and self.loops.items.len != 0 and hint_ty != recv.ty and
        self.tctx.isInt(hint_ty) and self.ast().nodes.items(.tag)[recv_node] == .expr_path)
    {
        const owner = self.concreteOwner(hint_ty, .empty);
        if (self.ws.interner.lookup(meth_name)) |name| {
            if (self.res.lookupMethod(owner, name)) |item| {
                const file = self.res.items.items(.file_id)[item];
                const tree = &self.ws.files.items(.ast)[file];
                const ret = tree.fnInfo(self.res.items.items(.ast_node)[item]).ret_ty;
                if (ret != root.parser.null_node and tree.nodes.items(.tag)[ret] == .ty_path and
                    tree.nodes.items(.rhs)[ret] == tree.nodes.items(.lhs)[ret] + 1 and
                    std.mem.eql(u8, self.ws.files.items(.lexed)[file].slice(self.ws.files.items(.src)[file], tree.nodes.items(.lhs)[ret]), "Self"))
                    recv = try self.convertPrimitive(recv, hint_ty);
            }
        }
    }
    // A concrete iterator owns its methods. Local SSA cursor handles instead
    // need inline lowering because their state cannot cross the call ABI.
    const base = self.tctx.derefAll(recv.ty);
    if (self.ws.library_file) |library| {
        if (self.ws.interner.lookup(meth_name)) |name| {
            if (self.res.lookupMethod(self.concreteOwner(base, .empty), name)) |method| {
                if (self.res.items.items(.file_id)[method] == library and self.takesReceiver(method)) {
                    const tree = &self.ws.files.items(.ast)[library];
                    const info = tree.fnInfo(self.res.items.items(.ast_node)[method]);
                    const param = tree.nodes.items(.main_tok)[info.params[0]];
                    const borrowed = self.ws.files.items(.lexed)[library].tokens.items(.tag)[param] == .amp;
                    const source = self.ast().nodes.items(.tag)[recv_node];
                    if (borrowed and context.depth == 0 and initial.ty == base and (source == .expr_call or source == .expr_method_call) and @import("../traits.zig").needsScopeDrop(self, base))
                        try @import("../core/memory_drops.zig").trackDrop(self, recv.val, null, base, 0, true);
                    return emitGenericItemCallWithReceiver(self, method, base, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
                }
            }
        }
    }
    if (FnLowerer.receiverItem(self.tctx, base) != root.NONE and !self.iterators.contains(recv.val) and
        operation != .into_iter and self.iteratorNextMethod(base) != null)
    {
        const owner = self.tctx.structNameSym(base) orelse return error.UnsupportedConstruct;
        const name = try self.ws.interner.intern(self.gpa, meth_name);
        const trait = self.ws.interner.lookup("Iterator") orelse return error.UnsupportedConstruct;
        if (try self.lookupDotMethod(base, owner, name) orelse self.traitMethodOrDefault(base, owner, trait, name)) |item| {
            if (self.takesReceiver(item))
                return emitGenericItemCallWithReceiver(self, item, base, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
        }
    }
    // Autoderef would discard the owned message representation of Box<dyn Error>.
    if (args.len == 0 and self.isBoxedError(recv.ty) and operation == .to_string)
        return displayString(self, recv);
    if (args.len == 1 and operation == .read_exact)
        return readExact(self, recv_node, recv, recv_lv, args[0]);
    const manual_ty = self.tctx.derefAll(recv.ty);
    if (self.tctx.isManuallyDrop(manual_ty) and !cloning) {
        const ptr = (try self.loadThroughRefs(recv)).val;
        const inner = self.tctx.types.items(.a)[manual_ty];
        return dispatch(self, context.project(try self.emitLoadTyped(ptr, 0, inner), .{ .ptr = ptr, .ty = inner }));
    }
    if (registry.narrow(WriterOp, operation)) |op| {
        if (self.bufWriterInner(self.tctx.derefAll(recv.ty))) |inner| {
            const wrapper = try self.loadThroughRefs(recv);
            if (op == .write or op == .write_all or op == .write_fmt) {
                if (args.len != 1) return error.UnsupportedConstruct;
                const bytes = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
                const result = try self.bufferedWrite(wrapper, inner, bytes);
                if (op != .write) return result;
                const success = try self.b.cmp(.cmp_eq, try self.b.load64(result.val, 0), try self.b.constU64(0));
                try self.b.store64(result.val, try self.b.select(.u64, success, bytes.len, try self.b.load64(result.val, 8)), 8);
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, try self.tctx.internIoError(self.gpa)), .val = result.val };
            }
            if (args.len != 0) return error.UnsupportedConstruct;
            if (op == .by_ref) return self.referenceValue(wrapper, true);
            if (op != .get_ref) {
                const flushed = try self.bufferedWrite(wrapper, inner, null);
                if (op == .flush) return flushed;
                if (op == .into_inner) {
                    try self.consumeLocal(recv_node, .move);
                    const result = try self.ioOk(try self.emitLoadTyped(wrapper.val, 24, inner));
                    const tag = try self.b.load64(flushed.val, 0);
                    try self.b.store64(result.val, tag, 0);
                    const failed = try self.b.createBlock();
                    const done = try self.b.createBlock();
                    try self.b.branch(tag, failed, done);
                    self.b.switchToBlock(failed);
                    try self.b.sealBlock(failed);
                    try self.b.store64(result.val, try self.b.load64(flushed.val, 8), 8);
                    try self.visitField(null, wrapper.val, 24, inner);
                    try self.b.jump(done);
                    self.b.switchToBlock(done);
                    try self.b.sealBlock(done);
                    _ = try self.b.call(try self.helper(.box_free), .void, &.{try self.b.load64(wrapper.val, 0)});
                    try self.b.store64(wrapper.val, try self.b.constU64(0), 0);
                    return result;
                }
            }
            return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner, op == .get_mut), .val = try self.b.gep(wrapper.val, try self.b.constU64(24), 1) };
        }
    }
    if (recv.lazy_payload_ref and args.len == 1 and operation == .with) {
        recv.lazy_payload_ref = false;
        return self.invokeInlineCallable(args[0], recv, hint_ty);
    }
    if (recv.lazy_payload_ref and args.len == 1 and operation == .try_with) {
        recv.lazy_payload_ref = false;
        const ok_hint: TypeId = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
            self.tctx.types.items(.a)[hint_ty]
        else
            typeck.TY_ERROR;
        const val = try self.invokeInlineCallable(args[0], recv, ok_hint);
        const res_ty = try self.tctx.internResult(self.gpa, val.ty, typeck.TY_VOID);
        const layout = self.tctx.layoutOf(res_ty);
        const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
        try self.b.store64(slot, try self.b.constU64(0), 0);
        if (val.ty != typeck.TY_VOID) try self.emitStoreTyped(slot, 8, val.ty, val);
        return .{ .kind = .agg_ptr, .ty = res_ty, .val = slot };
    }
    // Inspect the address before receiver autoderef.
    recv = try @import("../stdlib/pointer.zig").rawReceiver(self, recv, meth_name);
    const raw_tag = self.tctx.types.items(.tag)[recv.ty];
    const raw = raw_tag == .ptr_const or raw_tag == .ptr_mut;
    if (!raw and args.len == 0 and self.tctx.alloc_layout == manual_ty) {
        if (operation == .dangling_ptr) {
            // Layout guarantees a nonzero power of two. Its alignment is itself
            // a suitably aligned, non-dereferenceable address.
            const name = try self.ws.interner.intern(self.gpa, "NonNull");
            const ptr = try self.tctx.internPtr(self.gpa, typeck.TY_U8, false);
            const ty = try @import("deref.zig").nonNullWrapper(self, name, ptr);
            const address = try self.b.load64((try self.loadThroughRefs(recv)).val, 8);
            const slot = try self.emitEntryAlloca(8, 8);
            try self.b.store64(slot, address, 0);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
        const size = operation == .size;
        if (size or operation == .@"align")
            return self.emitLoadTyped((try self.loadThroughRefs(recv)).val, if (size) 0 else 8, typeck.TY_USIZE);
    }
    const non_null = !raw and self.tctx.types.items(.tag)[manual_ty] == .struct_ty and
        std.mem.eql(u8, self.ws.interner.get(self.tctx.structNameSym(manual_ty) orelse .empty), "NonNull");
    if (non_null and args.len == 1) {
        if (operation == .eq) return @import("../stdlib/pointer.zig").nonNullEqual(self, recv, args[0]);
        if (registry.narrow(PointerMath, operation)) |op| {
            if (op == .add or op == .sub or op == .offset or op == .byte_add or op == .byte_sub) {
                const field = self.tctx.lookupStructFieldByIndex(manual_ty, 0) orelse return error.UnsupportedConstruct;
                const tag = self.tctx.types.items(.tag)[field.ty];
                if (field.offset != 0 or (tag != .ptr_const and tag != .ptr_mut)) return error.UnsupportedConstruct;
                const wrapper = try self.loadThroughRefs(recv);
                const ptr = try self.emitLoadTyped(wrapper.val, field.offset, field.ty);
                const moved = try self.pointerMath(ptr, op, args[0]);
                // Return a fresh wrapper, preserving wide pointer metadata for byte moves.
                const layout = self.tctx.layoutOf(manual_ty);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                try self.emitStoreTyped(slot, field.offset, field.ty, moved);
                return .{ .kind = .agg_ptr, .ty = manual_ty, .val = slot };
            }
        }
    }
    if (args.len == 0 and operation == .cast) {
        if (raw or non_null) {
            const hint = try self.tctx.substituteType(self.gpa, hint_ty, &self.subst);
            const target = if (self.ast().method_turbofish.get(call_node)) |span|
                (if (span[1] == span[0] + 1) try @import("../call/simd.zig").vectorType(self, self.tokSlice(span[0])) else null) orelse try self.resolveTypeSpan(span[0], span[1] + @as(u32, @intFromBool(self.lexed().tokens.items(.tag)[span[1]] == .shr)))
            else if (raw and hint < self.tctx.types.len and (self.tctx.types.items(.tag)[hint] == .ptr_const or self.tctx.types.items(.tag)[hint] == .ptr_mut))
                self.tctx.derefType(hint)
            else if (non_null and self.tctx.structNameSym(hint) == self.tctx.structNameSym(manual_ty)) blk: {
                // Constructor-created wrappers have a pointer field but no nominal substitution.
                const hinted = self.tctx.lookupStructFieldByIndex(hint, 0) orelse return error.UnsupportedConstruct;
                const tag = self.tctx.types.items(.tag)[hinted.ty];
                if (tag != .ptr_const and tag != .ptr_mut) return error.UnsupportedConstruct;
                break :blk self.tctx.derefType(hinted.ty);
            } else if (raw) try @import("deref.zig").returnedCastTarget(self, call_node) else return error.UnsupportedConstruct;
            if (target == typeck.TY_ERROR) return error.UnsupportedConstruct;
            const ty = try self.tctx.internPtr(self.gpa, target, raw_tag == .ptr_mut);
            if (isPairType(self.tctx, ty)) return error.UnsupportedConstruct;
            if (raw) return .{ .kind = .scalar, .ty = ty, .val = recv.val };

            // NonNull is transparent over a pointer. Rebind its nominal argument
            // and retain only the data address when casting a wide pointer.
            const field = self.tctx.lookupStructFieldByIndex(manual_ty, 0) orelse return error.UnsupportedConstruct;
            const field_tag = self.tctx.types.items(.tag)[field.ty];
            if (field.offset != 0 or (field_tag != .ptr_const and field_tag != .ptr_mut)) return error.UnsupportedConstruct;
            const index = self.tctx.types.items(.a)[manual_ty];
            var key = typeck.GenericTypeKey{ .item_id = self.tctx.structs.items(.item_id)[index] };
            var subst = self.tctx.structs.items(.subst)[index];
            if (key.item_id == root.NONE) {
                const result = try @import("deref.zig").nonNullWrapper(self, self.tctx.structs.items(.name)[index], ty);
                return .{ .kind = .agg_ptr, .ty = result, .val = (try self.loadThroughRefs(recv)).val };
            }
            if (key.item_id >= self.res.items.len or subst.len != 1) return error.UnsupportedConstruct;
            key.setTypeArg(0, target);
            subst.args[0] = target;
            const result = try typeck.instantiateGenericType(self.gpa, self.ws, self.res, self.tctx, key, subst);
            if (result == typeck.TY_ERROR) return error.UnsupportedConstruct;
            const value = try self.loadThroughRefs(recv);
            return .{ .kind = .agg_ptr, .ty = result, .val = value.val };
        }
    }
    if (raw) {
        if (pointerOp(meth_name, args.len, true)) |op| return self.pointerOperation(recv, op, args);
        if (args.len == 0 and (operation == .cast_mut or operation == .cast_const)) {
            recv.ty = try self.tctx.internPtr(self.gpa, self.tctx.derefType(recv.ty), operation == .cast_mut);
            return recv;
        }
        if (args.len == 1) {
            if (registry.narrow(PointerMath, operation)) |op| return self.pointerMath(recv, op, args[0]);
        }
        if (args.len == 0 and operation == .is_null)
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, recv.val, try self.b.constU64(0)) };
        const mutable = operation == .as_mut;
        if (args.len == 0 and (mutable or operation == .as_ref)) {
            if (mutable and raw_tag != .ptr_mut) return error.UnsupportedConstruct;
            const ref_ty = try self.tctx.internRef(self.gpa, self.tctx.types.items(.a)[recv.ty], mutable);
            if (isPairType(self.tctx, ref_ty)) return error.UnsupportedConstruct;
            const opt = try self.emitOptionNone(try self.tctx.internOption(self.gpa, ref_ty));
            try self.b.store64(opt.val, try self.b.cmp(.cmp_ne, recv.val, try self.b.constU64(0)), 0);
            try self.b.store64(opt.val, recv.val, 8);
            return opt;
        }
        if (self.tctx.builtinOwner(recv.ty)) |owner_name| {
            if (self.ws.interner.lookup(owner_name)) |owner| {
                const method = try self.ws.interner.intern(self.gpa, meth_name);
                if (self.res.lookupMethodOrTraitDefault(owner, method)) |item|
                    return emitGenericItemCallWithReceiver(self, item, recv.ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
            }
        }
    }
    // A generic &mut R can itself borrow a reader reference. Keep the
    // innermost borrow so slice reads advance the caller's cursor.
    if ((args.len == 1 and (operation == .read or operation == .write_all)) or
        (args.len == 0 and operation == .flush))
    {
        while (recv.kind == .scalar and self.tctx.types.items(.tag)[recv.ty] == .ref_mut) {
            const inner = self.tctx.derefType(recv.ty);
            if (self.tctx.types.items(.tag)[inner] != .ref_mut or self.tctx.isFatSlice(inner)) break;
            recv = try self.emitLoadTyped(recv.val, 0, inner);
        }
    }
    if (recv.kind == .scalar and self.tctx.isFatSlice(self.tctx.derefType(recv.ty))) {
        // Read through &mut &[u8] must advance the original slice descriptor.
        if (self.tctx.derefType(recv.ty) == typeck.TY_SLICE_U8) {
            if (try self.readerMethod(recv, recv_lv, meth_name, args)) |value| return value;
        }
        recv = try self.emitLoadTyped(recv.val, 0, self.tctx.derefType(recv.ty));
    }
    // Borrow the pointee without creating a second owner.
    if (recv.kind == .slice and self.tctx.types.items(.tag)[recv.ty] == .box_ty and args.len == 0) {
        const mutable = operation == .as_mut or operation == .deref_mut;
        if (mutable or operation == .as_ref or operation == .deref or
            operation == .borrow)
        {
            const inner = self.tctx.derefType(recv.ty);
            if (mutable) try self.requireMutablePath(initial.ty, inner);
            recv.ty = try self.tctx.internRef(self.gpa, inner, mutable);
            return recv;
        }
    }
    // Resolve Cow's own methods before dispatching through its borrowed view.
    const cow_recv_ty = self.tctx.derefAll(recv.ty);
    if (!cloning and cow_recv_ty < self.tctx.types.len and self.tctx.types.items(.tag)[cow_recv_ty] == .cow_ty) {
        if (args.len == 0) {
            if (operation == .into_owned) {
                try self.consumeLocal(recv_node, .move);
                return self.cowOwned(recv, cow_recv_ty, false);
            }
            if (operation == .to_mut) return self.cowOwned(recv, cow_recv_ty, true);
        }
        recv = try self.coerceToByteSlice(recv);
        if (args.len == 0 and operation == .deref) return recv;
        if (args.len == 0 and operation == .as_ref) {
            if (hint_ty == typeck.TY_SLICE_U8) {
                var bytes = recv;
                bytes.ty = typeck.TY_SLICE_U8;
                return bytes;
            }
            return recv;
        }
    }
    const time_ty = self.tctx.derefAll(recv.ty);
    if (time_ty == typeck.TY_CHAR or time_ty == typeck.TY_U8) {
        if (try self.charOrByteMethod(recv, meth_name, args)) |value| return value;
    }
    if (time_ty != typeck.TY_ERROR and (time_ty == (self.tctx.hostType(.Command) orelse typeck.TY_ERROR) or
        time_ty == (self.tctx.hostType(.Child) orelse typeck.TY_ERROR) or time_ty == (self.tctx.hostType(.ExitStatus) orelse typeck.TY_ERROR)))
    {
        if (try self.processMethod(try self.loadThroughRefs(recv), meth_name, args)) |value| return value;
    }
    if (args.len == 0 and time_ty == typeck.TY_ORDERING and operation == .reverse) {
        const order = try self.loadThroughRefs(recv);
        return .{ .kind = .scalar, .ty = time_ty, .val = try self.b.sub(try self.b.constU64(0), order.val) };
    }
    if (try @import("../stdlib.zig").mpscMethod(self, recv, time_ty, operation, args, hint_ty, recv_node)) |res| return res;
    if (args.len == 1 and operation == .spawn and self.tctx.hostType(.Scope) == self.tctx.derefAll(recv.ty))
        return self.spawnThread(args[0]);
    const finished = operation == .is_finished;
    if (args.len == 0 and (finished or operation == .join)) {
        const dyn_sym = self.tctx.dynTraitSym(recv.ty);
        const marker = dyn_sym orelse self.tctx.structNameSym(recv.ty);
        if (marker != null and std.mem.eql(u8, self.ws.interner.get(marker.?), typeck.TypeContext.join_handle_name)) {
            const result = if (dyn_sym != null) blk: {
                var task = try self.loadThroughRefs(recv);
                const state = task.val;
                if (finished) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.atomicLoad(.u64, try self.b.gep(state, try self.b.constU64(@import("../stdlib.zig").ThreadBlock.finished), 1)) };
                task.val = try self.b.load64(state, 0);
                break :blk try self.emitFnPointerCall(task, &.{});
            } else blk: {
                if (finished) return error.UnsupportedConstruct;
                const task = self.tctx.lookupStructFieldByIndex(recv.ty, 0) orelse return error.UnsupportedConstruct;
                const env = Val{ .kind = .agg_ptr, .ty = task.ty, .val = recv.val };
                break :blk try self.emitClosureCall(task.ty, env, &.{}, typeck.TY_ERROR);
            };
            const any = try self.tctx.internDynTrait(self.gpa, try self.ws.interner.intern(self.gpa, "Any"), null);
            const payload = try self.tctx.internBox(self.gpa, any);
            return self.emitResultOk(result, try self.tctx.internResult(self.gpa, result.ty, payload));
        }
    }
    if (cloning) {
        var value = recv;
        const recv_tag = self.tctx.types.items(.tag)[recv.ty];
        if (recv.kind == .scalar and (recv_tag == .ref_imm or recv_tag == .ref_mut))
            value = try self.emitLoadTyped(recv.val, 0, self.tctx.derefType(recv.ty));
        return self.emitDeepClone(value, value.ty);
    }
    if (time_ty == typeck.TY_INSTANT or time_ty == typeck.TY_DURATION) {
        if (try self.timeMethod(recv, time_ty, meth_name, args)) |result| return result;
    }
    if (args.len == 0 and (operation == .valid_up_to or operation == .error_len) and self.tctx.derefAll(recv.ty) == try self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "Utf8Error"))) {
        const detail = if (recv.ty == self.tctx.derefAll(recv.ty)) recv.val else try self.b.load64(recv.val, 0);
        if (operation == .valid_up_to) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.lsr(detail, try self.b.constU64(2)) };
        const n = try self.b.bitAnd(detail, try self.b.constU64(3));
        const opt = try self.emitOptionSome(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = n }, typeck.TY_ERROR);
        try self.b.store64(opt.val, try self.b.cmp(.cmp_ne, n, try self.b.constU64(0)), 0);
        return opt;
    }
    const buffer_ty = self.tctx.derefAll(recv.ty);
    // Resolve shared string views before looking up unrelated trait impls
    // on the buffer owner. All these views borrow the same pointer and length.
    if (args.len == 0 and operation == .as_ref and
        (buffer_ty == typeck.TY_STR or self.tctx.types.items(.tag)[buffer_ty] == .string_ty) and
        (hint_ty == typeck.TY_SLICE_U8 or
            (self.tctx.types.items(.tag)[hint_ty] == .ref_imm and self.tctx.derefType(hint_ty) == typeck.TY_STR)))
    {
        var view = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
        view.ty = hint_ty;
        return view;
    }
    if (args.len == 0 and buffer_ty == try self.tctx.internIoError(self.gpa)) {
        const IoErrorMethod = enum { kind, raw_os_error, get_ref, into_inner, downcast };
        if (registry.narrow(IoErrorMethod, operation) != null)
            return self.ioErrorMethod(try self.loadThroughRefs(recv), meth_name, call_node);
    }
    if (args.len == 0 and self.isAnyhowError(buffer_ty)) {
        if (operation == .chain) {
            const source = try self.loadThroughRefs(recv);
            const cursor = self.allocVarId();
            try self.b.writeVar(cursor, self.b.current_block, source.val);
            return self.iteratorHandle(.{ .source = source, .builtin = .causes, .index = cursor, .end = try self.iteratorCounter() });
        }
        if (operation == .downcast_ref) {
            const span = self.ast().method_turbofish.get(call_node) orelse return error.UnsupportedConstruct;
            const target = try self.resolveTypeSpan(span[0], span[1]);
            if (target == typeck.TY_ERROR) return error.UnsupportedConstruct;
            const reference = try self.tctx.internRef(self.gpa, target, false);
            const payload = try self.b.load64(recv.val, 16);
            const actual = try self.b.load64(payload, 0);
            const ptr = try self.b.gep(payload, try self.b.constU64(16), 1);
            const result = try self.emitOptionSome(.{ .kind = .scalar, .ty = reference, .val = ptr }, typeck.TY_ERROR);
            try self.b.store64(result.val, try self.b.cmp(.cmp_eq, actual, try self.b.constU64(try self.tctx.runtimeType(target))), 0);
            return result;
        }
    }
    if (buffer_ty < self.tctx.types.len and self.tctx.types.items(.tag)[buffer_ty] == .string_ty) {
        const owner_id = self.tctx.types.items(.a)[buffer_ty];
        const owner: SymId = if (owner_id == 0) try self.ws.interner.intern(self.gpa, "String") else @fromBackingInt(@intCast(owner_id));
        if (args.len == 0 and std.mem.eql(u8, self.ws.interner.get(owner), "std::ffi::CString")) {
            const bytes = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
            if (operation == .as_ptr) return .{ .kind = .scalar, .ty = try self.tctx.internPtr(self.gpa, typeck.TY_I8, false), .val = bytes.val };
            if (operation == .as_bytes_with_nul) return bytes;
            if (operation == .as_bytes) {
                var view = bytes;
                view.len = try self.b.sub(bytes.len, try self.b.constU64(1));
                return view;
            }
        }
        if (args.len == 0 and std.mem.eql(u8, self.ws.interner.get(owner), "std::ffi::NulError")) {
            if (operation == .nul_position) {
                const bytes = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.memchr(bytes.val, try self.b.constU64(0), bytes.len) };
            }
            if (operation == .into_vec) {
                try self.consumeLocal(recv_node, .move);
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internVec(self.gpa, typeck.TY_U8), .val = (try self.loadThroughRefs(recv)).val };
            }
        }
        // PathBuf derefs to Path. Resolve its native borrow before the
        // shared buffer ABI can dispatch to an unrelated AsRef on str.
        if (args.len == 0 and operation == .as_ref and
            (hint_ty == typeck.TY_ERROR or self.tctx.derefAll(hint_ty) == typeck.TY_STR))
        {
            const owner_name = self.ws.interner.get(owner);
            if (std.mem.eql(u8, owner_name, "PathBuf"))
                return self.borrowedPath(try self.loadThroughRefs(recv));
            if (std.mem.eql(u8, owner_name, "OsString") or std.mem.eql(u8, owner_name, "String")) {
                var view = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
                return view;
            }
        }
        const method = try self.ws.interner.intern(self.gpa, meth_name);
        if (self.res.lookupMethodOrTraitDefault(owner, method)) |item|
            return emitGenericItemCallWithReceiver(self, item, buffer_ty, recv, recv_node, args, self.ast().method_turbofish.get(call_node), hint_ty);
        if (args.len == 0 and owner_id == 0 and operation == .alternate)
            return @import("../expr/format.zig").formatterAlternate(self, initial);
        if (args.len == 0 and owner_id == 0 and initial.ty == try self.tctx.internRef(self.gpa, buffer_ty, true)) {
            if (operation == .sign_plus)
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(0) };
            if (operation == .width)
                return self.emitOptionNone(try self.tctx.internOption(self.gpa, typeck.TY_USIZE));
        }
        if (args.len == 0 and std.mem.eql(u8, self.ws.interner.get(owner), "OsString")) {
            if (operation == .encode_wide) return @import("string_vec.zig").encodeWide(self, recv);
            if (operation == .as_encoded_bytes) return self.coerceToByteSlice(try self.loadThroughRefs(recv));
            if (operation == .into_vec) {
                try self.consumeLocal(recv_node, .move);
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internVec(self.gpa, typeck.TY_U8), .val = recv.val };
            }
            if (operation == .as_os_str) {
                var view = try self.coerceToByteSlice(recv);
                view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
                return view;
            }
        }
        if (args.len == 0 and std.mem.eql(u8, self.ws.interner.get(owner), "std::string::FromUtf8Error")) {
            if (operation == .into_bytes) {
                try self.consumeLocal(recv_node, .move);
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internVec(self.gpa, typeck.TY_U8), .val = (try self.loadThroughRefs(recv)).val };
            }
            if (operation == .as_bytes) return self.coerceToByteSlice(try self.loadThroughRefs(recv));
        }
        if (args.len == 0 and operation == .into_string and std.mem.eql(u8, self.ws.interner.get(owner), "OsString")) {
            try self.consumeLocal(recv_node, .move);
            const bytes = try self.coerceToByteSlice(recv);
            const valid = try self.b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ bytes.val, bytes.len });
            const string = try self.tctx.internString(self.gpa);
            const result = try self.emitResultOk(.{ .kind = .agg_ptr, .ty = string, .val = recv.val }, try self.tctx.internResult(self.gpa, string, buffer_ty));
            try self.b.store64(result.val, try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0)), 0);
            return result;
        }
    }
    if (args.len == 0 and operation == .parse) {
        const parse_source = self.tctx.derefAll(recv.ty);
        if (parse_source == typeck.TY_STR or self.tctx.types.items(.tag)[parse_source] == .string_ty) {
            var target = if (self.ast().method_turbofish.get(call_node)) |span|
                try self.resolveTypeSpan(span[0], span[1])
            else if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
                self.tctx.types.items(.a)[hint_ty]
            else
                hint_ty;
            target = try self.tctx.substituteType(self.gpa, target, &self.subst);
            if (target == typeck.TY_ERROR) target = try literalAddressType(self, recv_node);
            if (target != typeck.TY_ERROR and target != typeck.TY_VOID) return self.parseValue(target, recv);
        }
    }
    return @import("cells_iter.zig").dispatch(self, context, recv);
}

pub fn displayString(self: *FnLowerer, recv: Val) anyerror!Val {
    const dest = try self.newBuffer(try self.tctx.internString(self.gpa));
    try self.formatValue(dest, recv, "");
    return dest;
}
