const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const TypeId = root.TypeId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const other_code = FnLowerer.other_code;
const io_custom_tag = FnLowerer.io_custom_tag;
const io_kind_tag = FnLowerer.io_kind_tag;
const CallSite = @import("dispatch.zig").CallSite;
const lowerOwnedArgument = @import("construct.zig").lowerOwnedArgument;
const lowerArgument = @import("construct.zig").lowerArgument;
const segmentTurbofish = @import("generic_call.zig").segmentTurbofish;

pub fn lowerVariantsAndBuiltins(self: *FnLowerer, site: *const CallSite) anyerror!?Val {
    const args = site.args;
    const callee_node = site.callee_node;
    const hint_ty = site.hint_ty;
    const path_end = site.path_end;
    const segs = site.segs;
    const last_str = site.last_str;
    const alias_ty = site.alias_ty;
    const builtin_alias = site.builtin_alias;
    const scoped_owner = site.scoped_owner;
    const imported_fn = site.imported_fn;

    const neon_name: ?[]const u8 = blk: {
        if (imported_fn) |alias| {
            if (std.mem.eql(u8, self.ws.interner.get(alias.namespace), "aarch64"))
                break :blk self.ws.interner.get(alias.name);
        }
        if (segs.len < 2 or scoped_owner != null) break :blk null;
        const module = if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
        break :blk if (std.mem.eql(u8, module, "aarch64")) last_str else null;
    };
    if (neon_name) |name| {
        if (std.meta.stringToEnum(resolve.NeonIntrinsic, name)) |op|
            return try self.lowerNeon(op, args);
        if (try self.lowerNeonFamily(name, args)) |v| return v;
    }
    const thread_fn: ?[]const u8 = blk: {
        if (imported_fn) |alias| {
            if (std.mem.eql(u8, self.ws.interner.get(alias.namespace), "thread"))
                break :blk self.ws.interner.get(alias.name);
        }
        if (scoped_owner != null or (segs.len != 2 and segs.len != 3)) break :blk null;
        if (segs.len == 3 and !std.mem.eql(u8, self.tokSlice(segs.toks[0]), "std")) break :blk null;
        const module = if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
        break :blk if (std.mem.eql(u8, module, "thread")) last_str else null;
    };
    if (thread_fn) |name| {
        if (args.len == 1 and std.mem.eql(u8, name, "sleep")) {
            const duration = (try lowerArgument(self, args[0], typeck.TY_DURATION) orelse return try self.poisonVal());
            if (duration.ty != typeck.TY_DURATION) return error.UnsupportedConstruct;
            _ = try self.b.call(try self.helper(.thread_sleep), .void, &.{try self.toScalar(duration)});
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (args.len == 0 and std.mem.eql(u8, name, "yield_now")) {
            _ = try self.b.call(try self.helper(.thread_yield), .void, &.{});
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (args.len == 0 and std.mem.eql(u8, name, "panicking"))
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (self.opts.mode == .native) try self.b.load64(try self.b.globalAddr(runtime_helpers.PANICKING_OFF), 0) else try self.b.constU64(0) };
    }
    if (args.len == 1 and segs.len >= 2 and std.mem.eql(u8, last_str, "force") and
        std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "LazyLock") and scoped_owner == null)
    {
        var forced = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
        if (!forced.lazy_payload_ref) return error.UnsupportedConstruct;
        forced.lazy_payload_ref = false;
        return try self.coercePair(forced, hint_ty);
    }
    if (args.len == 0 and
        (segs.len == 2 or (segs.len == 3 and (std.mem.eql(u8, self.tokSlice(segs.toks[0]), "std") or
            std.mem.eql(u8, self.tokSlice(segs.toks[0]), "core")))) and
        std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "hint") and scoped_owner == null)
    {
        // A spin hint may be a no-op on the single-threaded target.
        if (std.mem.eql(u8, last_str, "spin_loop"))
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        if (std.mem.eql(u8, last_str, "unreachable_unchecked")) {
            try self.emitTrap(101);
            return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
        }
    }
    if (segs.len >= 2 and args.len == 2 and std.mem.eql(u8, last_str, "fmt")) {
        const trait_name = self.tokSlice(segs.toks[segs.len - 2]);
        const hex = std.mem.eql(u8, trait_name, "LowerHex");
        if (hex or std.mem.eql(u8, trait_name, "Display") or std.mem.eql(u8, trait_name, "Debug")) {
            const receiver = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
            const id = self.formatMethod(self.tctx.derefAll(receiver.ty), trait_name) catch |err| {
                if (err != error.UnknownFunction) return err;
                const dest = try self.loadThroughRefs((try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return try self.poisonVal()));
                if (dest.ty != try self.tctx.internString(self.gpa)) return error.UnsupportedConstruct;
                if (hex) {
                    if (!self.tctx.isInt(self.tctx.derefAll(receiver.ty))) return error.UnknownFunction;
                    const alt = try @import("../expr/format.zig").formatterAlternate(self, dest);
                    var prefix = try self.literalBytes("0x", typeck.TY_SLICE_U8);
                    prefix.len = try self.b.select(.u64, alt.val, prefix.len, try self.b.constU64(0));
                    try self.extendVec(dest, prefix);
                    try self.formatValue(dest, receiver, "x");
                    return try self.formatOk();
                }
                try self.formatValue(dest, receiver, if (std.mem.eql(u8, trait_name, "Debug")) "?" else "");
                return try self.formatOk();
            };
            return try self.emitDirectCall(id, receiver, args[1..]);
        }
    }
    if (self.explicitStdOwner(segs) and args.len <= 2) {
        const alias = self.importedOwner(segs);
        const owner = if (alias) |resolved| self.ws.interner.get(resolved.name) else self.tokSlice(segs.toks[segs.len - 2]);
        const module = if (alias) |resolved| self.ws.interner.get(resolved.namespace) else self.tokSlice(segs.toks[segs.len - 3]);
        if (std.mem.eql(u8, owner, "Error") and std.mem.eql(u8, module, "io")) {
            const io_ty = try self.tctx.internIoError(self.gpa);
            if (args.len == 0 and std.mem.eql(u8, last_str, "last_os_error")) {
                const sym = try self.out.module.internExternSym(self.gpa, "__error");
                const ptr = try self.b.callIndirect(try self.b.externAddr(sym), .ptr, &.{});
                const code = try self.b.load32(ptr, 0);
                return .{ .kind = .scalar, .ty = io_ty, .val = try self.signExtendFromType(code, typeck.TY_I32) };
            }
            if (args.len == 1 and std.mem.eql(u8, last_str, "from_raw_os_error")) {
                const code = (try lowerArgument(self, args[0], typeck.TY_I32) orelse return try self.poisonVal());
                return .{ .kind = .scalar, .ty = io_ty, .val = try self.signExtendFromType(try self.toScalar(code), typeck.TY_I32) };
            }
            if (args.len == 1 and std.mem.eql(u8, last_str, "from")) {
                const source = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
                if (source.ty == io_ty) return source;
                if (source.ty != typeck.TY_I64) {
                    const io_sym = try self.ws.interner.intern(self.gpa, owner);
                    return try self.callFromImpl(io_sym, io_ty, source, null) orelse error.UnsupportedConstruct;
                }
                return .{ .kind = .scalar, .ty = io_ty, .val = try self.b.bitOr(try self.b.constU64(io_kind_tag), try self.b.bitAnd(source.val, try self.b.constU64(0xffffffff))) };
            }
            if ((args.len == 1 and std.mem.eql(u8, last_str, "other")) or
                (args.len == 2 and std.mem.eql(u8, last_str, "new")))
            {
                const kind = if (args.len == 1) try self.b.constU64(other_code) else try self.toScalar((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
                const input = (try lowerArgument(self, args[args.len - 1], typeck.TY_ERROR) orelse return try self.poisonVal());
                const message_ty = try self.tctx.internAnyhowError(self.gpa, self.ws);
                const message = try self.errorWithCause(input, message_ty, .{ .io_kind = kind });
                return .{ .kind = .scalar, .ty = io_ty, .val = try self.b.bitOr(message.val, try self.b.constU64(io_custom_tag)) };
            }
        }
    }
    if (args.len == 1) {
        if (self.parsePathTarget(callee_node, hint_ty)) |target| return try self.parseValue(target, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
        const imported = self.importedOwner(segs);
        const namespace = builtin_alias orelse if (imported) |alias| self.ws.interner.get(alias.name) else if (segs.len >= 2) self.tokSlice(segs.toks[segs.len - 2]) else "";
        if ((segs.len >= 3 or imported != null) and std.mem.eql(u8, namespace, "Error")) {
            const module = if (imported) |alias| self.ws.interner.get(alias.namespace) else self.tokSlice(segs.toks[segs.len - 3]);
            if (std.mem.eql(u8, module, "anyhow") and (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "from") or std.mem.eql(u8, last_str, "msg")))
                return try self.eraseError((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()), try self.tctx.internAnyhowError(self.gpa, self.ws));
        }
        const atomic_fn = if (imported_fn) |alias|
            std.mem.eql(u8, self.ws.interner.get(alias.namespace), "atomic")
        else
            scoped_owner == null and std.mem.eql(u8, namespace, "atomic");
        const fn_name = if (imported_fn) |alias| self.ws.interner.get(alias.name) else last_str;
        if (atomic_fn and (std.mem.eql(u8, fn_name, "fence") or std.mem.eql(u8, fn_name, "compiler_fence"))) {
            try self.checkAtomicOrder(args[0], .fence);
            try self.b.atomicFence();
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (scoped_owner == null and std.mem.eql(u8, namespace, "Box") and
            (std.mem.eql(u8, last_str, "into_raw") or std.mem.eql(u8, last_str, "from_raw")))
        {
            const into = std.mem.eql(u8, last_str, "into_raw");
            // Box<T> fixes the target of an inferred raw pointer cast in from_raw.
            const input_hint = if (!into and hint_ty < self.tctx.types.len and
                self.tctx.types.items(.tag)[hint_ty] == .box_ty and self.tctx.types.items(.b)[hint_ty] == 0)
                try self.tctx.internPtr(self.gpa, self.tctx.derefType(hint_ty), true)
            else
                typeck.TY_ERROR;
            var input = (try lowerOwnedArgument(self, args[0], input_hint) orelse return try self.poisonVal());
            const required: typeck.TypeTag = if (into) .box_ty else .ptr_mut;
            if (self.tctx.types.items(.tag)[input.ty] != required) return error.UnsupportedConstruct;
            if (input.kind != .slice and input.kind != .scalar) return error.UnsupportedConstruct;
            if (into and self.tctx.types.items(.b)[input.ty] != 0) return error.UnsupportedConstruct;
            const elem = self.tctx.types.items(.a)[input.ty];
            input.ty = if (into) try self.tctx.internPtr(self.gpa, elem, true) else try self.tctx.internBox(self.gpa, elem);
            if ((self.tctx.isFatSlice(input.ty) or self.tctx.isDstRef(input.ty)) != (input.kind == .slice)) return error.UnsupportedConstruct;
            return input;
        }
        if (scoped_owner == null and std.mem.eql(u8, last_str, "new")) {
            if (std.mem.eql(u8, namespace, "Mutex") or std.mem.eql(u8, namespace, "RwLock") or std.mem.eql(u8, namespace, "RefCell")) {
                const inner = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .mutex_ty)
                    self.tctx.types.items(.a)[hint_ty]
                else
                    typeck.TY_ERROR;
                const payload = (try lowerOwnedArgument(self, args[0], inner) orelse return try self.poisonVal());
                return try self.newLock(payload, if (std.mem.eql(u8, namespace, "RefCell"))
                    try self.tctx.internRefCell(self.gpa, payload.ty)
                else
                    try self.tctx.internLock(self.gpa, payload.ty, std.mem.eql(u8, namespace, "RwLock")));
            }
        }
        if (scoped_owner == null and (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "get_mut"))) {
            const pointer = std.mem.eql(u8, namespace, "AtomicPtr");
            const scalar_ty = if (self.tctx.types.items(.tag)[alias_ty] == .atomic_ty)
                self.tctx.types.items(.a)[alias_ty]
            else
                typeck.atomicScalarType(namespace);
            if (pointer or scalar_ty != null) {
                if (std.mem.eql(u8, last_str, "get_mut")) {
                    const receiver = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
                    if (self.tctx.types.items(.tag)[receiver.ty] != .ref_mut) return error.UnsupportedConstruct;
                    const cell = try self.loadThroughRefs(receiver);
                    if (self.tctx.types.items(.tag)[cell.ty] != .atomic_ty) return error.UnsupportedConstruct;
                    const payload_ty = self.tctx.types.items(.a)[cell.ty];
                    if (if (pointer) self.tctx.types.items(.tag)[payload_ty] != .ptr_mut else payload_ty != scalar_ty.?)
                        return error.UnsupportedConstruct;
                    return try self.atomicMethod(cell, last_str, args[1..]);
                }
                const expected: TypeId = if (pointer)
                    if (self.tctx.types.items(.tag)[hint_ty] == .atomic_ty) self.tctx.types.items(.a)[hint_ty] else typeck.TY_ERROR
                else
                    scalar_ty.?;
                const value = (try lowerArgument(self, args[0], expected) orelse return try self.poisonVal());
                const inner = if (pointer) value.ty else expected;
                if (pointer and self.tctx.types.items(.tag)[inner] != .ptr_mut) return error.UnsupportedConstruct;
                const layout = self.tctx.layoutOf(inner);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                try self.emitStoreTyped(slot, 0, inner, value);
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internAtomic(self.gpa, inner), .val = slot };
            }
        }
        if (scoped_owner == null and (std.mem.eql(u8, namespace, "Cell") or std.mem.eql(u8, namespace, "UnsafeCell")) and std.mem.eql(u8, last_str, "new")) {
            const cell_ty = if (builtin_alias != null) alias_ty else hint_ty;
            const explicit = if (segs.len >= 2 and builtin_alias == null)
                segmentTurbofish(self.lexed(), segs.toks[segs.len - 2], segs.toks[segs.len - 1] - 1)
            else
                null;
            const hinted_inner = if (explicit) |span|
                try self.resolveTypeSpan(span[0], if (self.lexed().tokens.items(.tag)[span[1]] == .shr) span[1] + 1 else span[1])
            else if (cell_ty < self.tctx.types.len and self.tctx.types.items(.tag)[cell_ty] == .cell_ty)
                self.tctx.types.items(.a)[cell_ty]
            else
                typeck.TY_ERROR;
            const hinted = hinted_inner != typeck.TY_ERROR and hinted_inner < self.tctx.types.len and
                self.tctx.types.items(.tag)[hinted_inner] != .generic_param and
                self.tctx.types.items(.tag)[hinted_inner] != .type_var;
            const value = (try lowerOwnedArgument(self, args[0], if (hinted) hinted_inner else typeck.TY_ERROR) orelse return try self.poisonVal());
            return try self.cellValue(value, try self.tctx.internCell(self.gpa, if (hinted) hinted_inner else value.ty, std.mem.eql(u8, namespace, "UnsafeCell")));
        }
        if (std.mem.eql(u8, last_str, "black_box") and (segs.len == 1 or std.mem.eql(u8, namespace, "hint")))
            return try lowerOwnedArgument(self, args[0], hint_ty) orelse return try self.poisonVal();
    }

    if (scoped_owner == null and segs.len >= 2 and args.len == 1 and std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "Cow")) {
        const owned = std.mem.eql(u8, last_str, "Owned");
        const from = std.mem.eql(u8, last_str, "from");
        if (from or owned or std.mem.eql(u8, last_str, "Borrowed")) {
            const hinted = hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .cow_ty;
            const source = (try lowerOwnedArgument(self, args[0], if (owned and hinted) try self.cowOwnedType(hint_ty) else typeck.TY_ERROR) orelse return try self.poisonVal());
            if (from) return try self.cowFrom(source, hint_ty);
            return try self.makeCow(source, owned, hint_ty);
        }
    }

    // 0. Invoking a local closure variable (`append(i, dst)`, `name_to_index(name)`, `matched(m)`)!
    if (segs.len == 1) {
        const sym = try self.ws.interner.intern(self.gpa, last_str);
        if (self.lookupLocal(sym)) |loc| {
            if (self.recovering and loc.ty == typeck.TY_ERROR) return try self.poisonVal();
            const deref_ty = self.tctx.derefAll(loc.ty);
            if (deref_ty == loc.ty and deref_ty < self.tctx.types.len) {
                const resolved = try @import("resolve_call.zig").resolveBlockAlias(self, deref_ty);
                if (resolved != deref_ty and self.tctx.types.items(.tag)[resolved] == .fn_ptr) {
                    var ptr = try self.readLocal(loc);
                    ptr.ty = resolved;
                    return try self.emitFnPointerCall(ptr, args);
                }
            }
            if (deref_ty < self.tctx.types.len and (self.tctx.types.items(.tag)[deref_ty] == .fn_ptr or
                self.tctx.types.items(.tag)[deref_ty] == .dyn_callable))
            {
                return try self.emitFnPointerCall(try self.readLocal(loc), args);
            }
            if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .closure_ty) {
                const env_val = try self.loadThroughRefs(try self.readLocal(loc));
                return try self.emitClosureCall(deref_ty, env_val, args, hint_ty);
            }
        }
    }

    // Resolve qualified enum variants before prelude names such as Ok and Err.
    if (segs.len >= 2) {
        const enum_str = self.tokSlice(segs.toks[segs.len - 2]);
        const enum_sym = try self.ws.interner.intern(self.gpa, enum_str);
        if (segs.len == 2 and std.mem.eql(u8, enum_str, "Self") and self.self_ty < self.tctx.types.len and
            self.tctx.types.items(.tag)[self.self_ty] == .enum_ty)
        {
            const variant = try self.ws.interner.intern(self.gpa, last_str);
            if (self.tctx.lookupEnumVariant(self.self_ty, variant)) |loc|
                return try self.lowerVariantCall(self.self_ty, loc, args);
        }
        if (scoped_owner orelse (if (segs.len == 2 and !self.explicitStdOwner(segs)) self.res.lookupType(enum_sym) else null)) |type_item| {
            const enum_ty: ?TypeId = if (alias_ty != typeck.TY_ERROR) alias_ty else self.tctx.item_to_type.get(type_item);
            if (enum_ty) |base| {
                const tags = self.tctx.types.items(.tag);
                const ids = self.tctx.types.items(.a);
                const items = self.tctx.enums.items(.item_id);
                if (base < tags.len and tags[base] == .enum_ty) {
                    // The declaration may still have a generic payload. Use the
                    // instantiated layout only for the same nominal enum.
                    const ety = if (hint_ty < tags.len and tags[hint_ty] == .enum_ty and
                        items[ids[base]] != workspace.NONE and items[ids[base]] == items[ids[hint_ty]]) hint_ty else base;
                    const var_sym = try self.ws.interner.intern(self.gpa, last_str);
                    if (self.tctx.lookupEnumVariant(ety, var_sym)) |vloc| {
                        return try self.lowerVariantCall(ety, vloc, args);
                    }
                }
            }
        }
    }

    // 1. Built-in `Some(v)`, `Ok(v)`, `Err(e)`
    if (std.mem.eql(u8, last_str, "Some") and args.len == 1) {
        const opt_hint = try self.variantHint(segs, path_end, hint_ty, .option_ty, null);
        const inner_hint = if (opt_hint < self.tctx.types.len and self.tctx.types.items(.tag)[opt_hint] == .option_ty)
            self.tctx.types.items(.a)[opt_hint]
        else
            typeck.TY_ERROR;
        const iv = (try lowerOwnedArgument(self, args[0], inner_hint) orelse return try self.poisonVal());
        return try self.emitOptionSome(iv, opt_hint);
    }
    const is_ok = std.mem.eql(u8, last_str, "Ok");
    if (args.len == 1 and (is_ok or std.mem.eql(u8, last_str, "Err"))) {
        const result_hint = try self.variantHint(segs, path_end, hint_ty, .result_ty, null);
        const payload_hint = if (result_hint < self.tctx.types.len and self.tctx.types.items(.tag)[result_hint] == .result_ty)
            (if (is_ok) self.tctx.types.items(.a)[result_hint] else self.tctx.types.items(.b)[result_hint])
        else
            typeck.TY_ERROR;
        const payload = (try lowerOwnedArgument(self, args[0], payload_hint) orelse return try self.poisonVal());
        return if (is_ok) try self.emitResultOk(payload, result_hint) else try self.emitResultErr(payload, result_hint);
    }

    return null;
}
