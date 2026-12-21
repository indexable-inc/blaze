const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const TypeId = root.TypeId;
const Val = root.Val;
const isPairType = root.isPairType;
const ensureValidateUtf8Fn = root.ensureValidateUtf8Fn;
const FnLowerer = root.FnLowerer;
const isBorrowedPathConstructor = FnLowerer.isBorrowedPathConstructor;
const CallSite = @import("dispatch.zig").CallSite;
const lowerOwnedArgument = @import("construct.zig").lowerOwnedArgument;
const lowerArgument = @import("construct.zig").lowerArgument;
const unknownFunction = @import("construct.zig").unknownFunction;
const isConversion = @import("construct.zig").isConversion;
const lowerThreadScope = @import("threads.zig").lowerThreadScope;
const ipv4Call = @import("filesystem_net.zig").ipv4Call;
const tcpCall = @import("filesystem_net.zig").tcpCall;

// Builtin imports retain the namespace and symbol, but lose the nominal
// item. Recover it from core so CStr validation and errors use its Rust body.
fn coreFfiCall(self: *FnLowerer, site: *const CallSite) !?Val {
    const segs = site.segs;
    const alias = self.importedOwner(segs);
    if (alias) |binding| {
        if (!std.mem.eql(u8, self.ws.interner.get(binding.namespace), "ffi")) return null;
    } else {
        if (segs.len != 4 or !std.mem.eql(u8, self.tokSlice(segs.toks[1]), "ffi")) return null;
        const crate = self.tokSlice(segs.toks[0]);
        if (!std.mem.eql(u8, crate, "std") and !std.mem.eql(u8, crate, "core")) return null;
    }
    const symbols = &self.ws.interner;
    const core = self.res.externalScope(self.ws, self.file_id, symbols.lookup("core") orelse return null) orelse return null;
    const ffi = self.res.moduleSegment(self.ws, self.file_id, core, symbols.lookup("ffi") orelse return null, false, null) orelse return null;
    const owner = if (alias) |binding| binding.name else symbols.lookup(self.tokSlice(segs.toks[2])) orelse return null;
    const item = self.res.scopedType(ffi, owner) orelse return null;
    const ty = self.tctx.item_to_type.get(item) orelse return null;
    const method = symbols.lookup(site.last_str) orelse return null;
    const head = self.res.inherent_methods.get(.{ .owner = item, .name = method }) orelse return null;
    const target = self.selectMethod(ty, head, null, .{ .len = site.args.len, .first_node = site.args[0] }) orelse return null;
    return try self.emitGenericItemCall(target, ty, null, site.args, self.pathTurbofish(segs, site.path_end), site.hint_ty);
}

pub fn lowerStdOwner(self: *FnLowerer, site: *const CallSite) anyerror!?Val {
    if (try envCall(self, site)) |value| return value;
    const a = site.a;
    const args = site.args;
    const call_node = site.call_node;
    const callee_node = site.callee_node;
    const hint_ty = site.hint_ty;
    const segs = site.segs;
    const last_str = site.last_str;
    const alias_ty = site.alias_ty;
    const builtin_alias = site.builtin_alias;
    const scoped_owner = site.scoped_owner;

    if (args.len == 0 and segs.len >= 2 and (std.mem.eql(u8, last_str, "min_value") or std.mem.eql(u8, last_str, "max_value"))) {
        const spelling = self.tokSlice(segs.toks[segs.len - 2]);
        const ty = if (alias_ty != typeck.TY_ERROR) alias_ty else try self.associatedOwner(segs, try self.ws.interner.intern(self.gpa, spelling));
        if (self.tctx.isInt(ty)) {
            const signed = self.tctx.isSigned(ty);
            const magnitude: u7 = @intCast(self.tctx.layoutOf(ty).size * 8 - 1);
            const high = @as(u128, 1) << magnitude;
            const bits: u128 = if (std.mem.eql(u8, last_str, "min_value"))
                if (signed) 0 -% high else 0
            else if (signed)
                high - 1
            else
                high | (high - 1);
            if (self.tctx.isInt128(ty)) return try self.const128(ty, bits);
            return .{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(@truncate(bits)) };
        }
    }

    if (segs.len >= 2 and scoped_owner == null) {
        const owner_tok = segs.toks[segs.len - 2];
        const owner = builtin_alias orelse if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(owner_tok);
        if (args.len == 1 and std.mem.eql(u8, owner, "CStr")) {
            if (try coreFfiCall(self, site)) |value| return value;
        }
        if (args.len == 1 and std.mem.eql(u8, owner, "CString") and std.mem.eql(u8, last_str, "new")) {
            const value = try lowerOwnedArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal();
            return try @import("../stdlib/fmt_str.zig").newCString(self, value);
        }
        if (std.mem.eql(u8, owner, "NonNull")) {
            const checked = std.mem.eql(u8, last_str, "new");
            const from = std.mem.eql(u8, last_str, "from");
            const dangling = std.mem.eql(u8, last_str, "dangling");
            if ((dangling and args.len == 0) or (args.len == 1 and (checked or from or std.mem.eql(u8, last_str, "new_unchecked")))) {
                const tc = self.tctx;
                const name = try self.ws.interner.intern(self.gpa, owner);
                const hint = if (checked and tc.types.items(.tag)[hint_ty] == .option_ty) tc.types.items(.a)[hint_ty] else hint_ty;
                const hinted = tc.types.items(.tag)[hint] == .struct_ty and tc.structNameSym(hint) == name;
                const end = segs.toks[segs.len - 1] - 1;
                var elem = if (end > owner_tok + 3)
                    try self.resolveTypeSpan(owner_tok + 3, if (self.lexed().tokens.items(.tag)[end - 1] == .shr) end else end - 1)
                else if (hinted)
                    tc.derefType((tc.lookupStructFieldByIndex(hint, 0) orelse return error.UnsupportedConstruct).ty)
                else
                    typeck.TY_ERROR;
                var ptr: Val = undefined;
                if (dangling) {
                    if (elem == typeck.TY_ERROR or tc.types.items(.tag)[elem] == .generic_param) return error.UnsupportedConstruct;
                    ptr = .{ .kind = .scalar, .ty = try tc.internPtr(self.gpa, elem, false), .val = try self.b.constU64(tc.layoutOf(elem).@"align") };
                } else {
                    const expected = if (from or elem == typeck.TY_ERROR) typeck.TY_ERROR else try tc.internPtr(self.gpa, elem, true);
                    ptr = try lowerArgument(self, args[0], expected) orelse return try self.poisonVal();
                    const tag = tc.types.items(.tag)[ptr.ty];
                    if (if (from) tag != .ref_imm and tag != .ref_mut else tag != .ptr_mut) return error.UnsupportedConstruct;
                    const actual = tc.derefType(ptr.ty);
                    if (elem != typeck.TY_ERROR and elem != actual and tc.types.items(.tag)[elem] != .generic_param) return error.UnsupportedConstruct;
                    elem = actual;
                    ptr.ty = try tc.internPtr(self.gpa, elem, false);
                }
                // NonNull is a transparent struct containing a covariant pointer.
                // Keep the nominal type when the surrounding expression supplies it.
                const ty = if (hinted) hint else try tc.createAnonStruct(self.gpa, name, &.{try self.ws.interner.intern(self.gpa, "pointer")}, &.{ptr.ty});
                const field = tc.lookupStructFieldByIndex(ty, 0) orelse return error.UnsupportedConstruct;
                if (field.offset != 0 or field.ty != ptr.ty) return error.UnsupportedConstruct;
                const layout = tc.layoutOf(ty);
                const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
                try self.emitStoreTyped(slot, 0, field.ty, ptr);
                const result = Val{ .kind = .agg_ptr, .ty = ty, .val = slot };
                if (!checked) return result;
                return try self.emitTaggedOption(result, ty, try self.b.cmp(.cmp_ne, ptr.val, try self.b.constU64(0)));
            }
        }
        if (args.len == 0 and std.mem.eql(u8, owner, "Once") and std.mem.eql(u8, last_str, "new")) {
            const ty = try self.tctx.internSyncOnce(self.gpa, self.ws);
            const slot = try self.emitEntryAlloca(8, 8);
            try self.b.store64(slot, try self.b.constU64(0), 0);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
        if (std.mem.eql(u8, owner, "ManuallyDrop") and args.len == 1) {
            if (std.mem.eql(u8, last_str, "new")) {
                const end = segs.toks[segs.len - 1] - 1;
                const expected = if (builtin_alias != null) alias_ty else hint_ty;
                const inner = if (end > owner_tok + 3)
                    try self.resolveTypeSpan(owner_tok + 3, if (self.lexed().tokens.items(.tag)[end - 1] == .shr) end else end - 1)
                else if (self.tctx.isManuallyDrop(expected)) self.tctx.types.items(.a)[expected] else typeck.TY_ERROR;
                const value = (try lowerOwnedArgument(self, args[0], inner) orelse return try self.poisonVal());
                return try self.cellValue(value, try self.tctx.internManuallyDrop(self.gpa, if (inner == typeck.TY_ERROR) value.ty else inner));
            }
            const consume = std.mem.eql(u8, last_str, "into_inner");
            const destroy = std.mem.eql(u8, last_str, "drop");
            if (consume or destroy or std.mem.eql(u8, last_str, "take")) {
                const arg = (try lowerArgument(self, args[0], if (consume and hint_ty != typeck.TY_ERROR)
                    try self.tctx.internManuallyDrop(self.gpa, hint_ty)
                else
                    typeck.TY_ERROR) orelse return try self.poisonVal());
                if (!consume and self.tctx.types.items(.tag)[arg.ty] != .ref_mut) return error.UnsupportedConstruct;
                const wrapper = if (consume) arg.ty else self.tctx.derefType(arg.ty);
                if (!self.tctx.isManuallyDrop(wrapper)) return error.UnsupportedConstruct;
                const inner = self.tctx.types.items(.a)[wrapper];
                if (!destroy) return try self.emitSnapshot(arg.val, inner);
                try self.dropValue(try self.emitLoadTyped(arg.val, 0, inner));
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
        }
        if (std.mem.eql(u8, owner, "MaybeUninit")) {
            const array = std.mem.eql(u8, last_str, "uninit_array");
            const end = segs.toks[segs.len - 1] - 1;
            const array_hint = array and self.tctx.types.items(.tag)[hint_ty] == .array;
            const expected = if (array_hint) self.tctx.types.items(.a)[hint_ty] else hint_ty;
            var ty = if (builtin_alias != null) alias_ty else if (end > owner_tok + 3)
                try self.tctx.internMaybeUninit(self.gpa, try self.resolveTypeSpan(owner_tok + 3, if (self.lexed().tokens.items(.tag)[end - 1] == .shr) end else end - 1))
            else
                expected;
            if (args.len == 1 and std.mem.eql(u8, last_str, "new")) {
                const inner = if (self.tctx.isMaybeUninit(ty)) self.tctx.types.items(.a)[ty] else typeck.TY_ERROR;
                const value = (try lowerOwnedArgument(self, args[0], inner) orelse return try self.poisonVal());
                const payload = if (inner == typeck.TY_ERROR) value.ty else inner;
                return try self.cellValue(value, try self.tctx.internMaybeUninit(self.gpa, payload));
            }
            if (args.len != 0 or !self.tctx.isMaybeUninit(ty) or self.tctx.types.items(.a)[ty] == typeck.TY_ERROR)
                return error.UnsupportedConstruct;
            if (array) {
                const arg = segs.toks[segs.len - 1] + 3;
                const count = if (array_hint) self.tctx.types.items(.b)[hint_ty] else if (arg + 2 == a.nodes.items(.rhs)[callee_node])
                    std.math.cast(u32, typeck.parseRustInt(self.tokSlice(arg)) orelse return error.UnsupportedConstruct) orelse return error.UnsupportedConstruct
                else
                    return error.UnsupportedConstruct;
                ty = try self.tctx.internArray(self.gpa, ty, count);
            } else if (!std.mem.eql(u8, last_str, "uninit") and !std.mem.eql(u8, last_str, "zeroed")) return error.UnsupportedConstruct;
            const layout = self.tctx.layoutOf(ty);
            const slot = if (std.mem.eql(u8, last_str, "zeroed")) try self.zeroedSlot(ty) else try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
        if (args.len == 1 and isConversion(owner, last_str))
            return try self.convertInto((try lowerOwnedArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()), hint_ty);
        if (args.len == 1 and std.mem.eql(u8, owner, "thread")) {
            if (std.mem.eql(u8, last_str, "spawn")) return try @import("../stdlib.zig").spawnThread(self, args[0]);
            if (std.mem.eql(u8, last_str, "scope")) {
                const scope_ty = try self.tctx.internHost(self.gpa, self.ws, .Scope);
                return try lowerThreadScope(self, args[0], scope_ty, hint_ty);
            }
        }
        if (args.len == 0 and std.mem.eql(u8, owner, "thread") and std.mem.eql(u8, last_str, "available_parallelism")) {
            const runtime_caps = @import("../../runtime_caps.zig");
            const selector: ?u64 = if (comptime runtime_caps.CURRENT.parallelEnabled()) switch (@import("builtin").os.tag) {
                .macos => 58,
                .linux => 84,
                else => null,
            } else null;
            const one = try self.b.constU64(1);
            const count = if (self.opts.mode == .native and selector != null) blk: {
                const sym = try self.out.module.internExternSym(self.gpa, "sysconf");
                const n = try self.b.callIndirect(try self.b.externAddr(sym), .u64, &.{try self.b.constU64(selector.?)});
                break :blk try self.b.select(.u64, try self.b.cmp(.cmp_lt, n, one), one, n);
            } else one;
            const ty = try self.tctx.internNonZeroUsize(self.gpa, self.ws);
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.b.store64(slot, count, 0);
            const result_ty = try self.tctx.internResult(self.gpa, ty, try self.tctx.internIoError(self.gpa));
            return try self.emitResultOk(.{ .kind = .agg_ptr, .ty = ty, .val = slot }, result_ty);
        }
        if (args.len == 1 and std.mem.startsWith(u8, owner, "NonZero") and
            (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "new_unchecked")))
        {
            const suffix = owner["NonZero".len..];
            const scalar_hint = if (suffix.len != 0) blk: {
                if (suffix[0] != 'U' and suffix[0] != 'I') return null;
                var buf: [5]u8 = undefined;
                const name = std.ascii.lowerString(&buf, if (suffix.len <= buf.len) suffix else return null);
                break :blk root.primitiveFromName(name) orelse return null;
            } else if (owner_tok + 3 < segs.toks[segs.len - 1])
                try self.resolveTypeSpan(owner_tok + 3, segs.toks[segs.len - 1] - 2)
            else
                typeck.TY_ERROR;
            const value = try lowerArgument(self, args[0], scalar_hint) orelse return try self.poisonVal();
            const inner = if (scalar_hint == typeck.TY_ERROR) value.ty else scalar_hint;
            if (!self.tctx.isInt(inner)) return error.UnsupportedConstruct;
            const ty = if (inner == typeck.TY_USIZE)
                try self.tctx.internNonZeroUsize(self.gpa, self.ws)
            else
                try self.tctx.createAnonStruct(self.gpa, try self.ws.interner.intern(self.gpa, owner), &.{.empty}, &.{inner});
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.emitStoreTyped(slot, 0, inner, value);
            const nz = Val{ .kind = .agg_ptr, .ty = ty, .val = slot };
            if (std.mem.eql(u8, last_str, "new_unchecked")) return nz;
            const raw = if (self.tctx.layoutOf(inner).size == 16)
                try self.b.bitOr(try self.b.load64(slot, 0), try self.b.load64(slot, 8))
            else
                try self.toScalar(try self.emitLoadTyped(slot, 0, inner));
            return try self.emitTaggedOption(nz, ty, try self.b.cmp(.cmp_ne, raw, try self.b.constU64(0)));
        }
        if (std.mem.eql(u8, owner, "Command") and std.mem.eql(u8, last_str, "new") and args.len == 1) {
            const program = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
            const cmd = Val{ .kind = .agg_ptr, .ty = try self.tctx.internHost(self.gpa, self.ws, .Command), .val = try self.emitEntryAlloca(48, 8) };
            for (0..6) |i| try self.b.store64(cmd.val, try self.b.constU64(if (i < 3) 0 else std.math.maxInt(u64) - 3), @intCast(i * 8));
            try @import("../stdlib.zig").commandProgram(self, cmd, program);
            return cmd;
        }
        if (std.mem.eql(u8, owner, "Stdio")) {
            const fd = if (args.len == 1 and std.mem.eql(u8, last_str, "from"))
                try self.commandFd((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()))
            else if (args.len != 0) return unknownFunction(self, call_node, segs) else if (std.mem.eql(u8, last_str, "piped"))
                try self.b.constU64(std.math.maxInt(u64) - 1)
            else if (std.mem.eql(u8, last_str, "null"))
                try self.b.constU64(std.math.maxInt(u64) - 2)
            else if (std.mem.eql(u8, last_str, "inherit"))
                try self.b.constU64(std.math.maxInt(u64))
            else
                return unknownFunction(self, call_node, segs);
            const slot = try self.emitEntryAlloca(8, 8);
            try self.b.store64(slot, fd, 0);
            return .{ .kind = .agg_ptr, .ty = try self.tctx.internHost(self.gpa, self.ws, .Stdio), .val = slot };
        }
        if (args.len == 0 and (std.mem.eql(u8, owner, "Mutex") or std.mem.eql(u8, owner, "RwLock") or std.mem.eql(u8, owner, "RefCell") or std.mem.eql(u8, owner, "Wrapping")) and std.mem.eql(u8, last_str, "default")) {
            const ty = if (owner_tok + 2 < segs.toks[segs.len - 1])
                try self.resolveTypeSpan(owner_tok, segs.toks[segs.len - 1] - 1)
            else
                hint_ty;
            return try self.emitDefaultValue(ty);
        }
        if (args.len == 0 and (typeck.isOnceType(owner) or std.mem.eql(u8, owner, "Weak")) and
            (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "default")))
        {
            const ty = if (owner_tok + 2 < segs.toks[segs.len - 1] and self.lexed().tokens.items(.tag)[owner_tok + 2] == .lt)
                try self.resolveTypeSpan(owner_tok, segs.toks[segs.len - 1] - 1)
            else
                hint_ty;
            if (std.mem.eql(u8, owner, "Weak")) {
                const weak_ty = if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .weak_ty)
                    ty
                else
                    try self.tctx.internWeak(self.gpa, typeck.TY_ERROR);
                return .{ .kind = .scalar, .ty = weak_ty, .val = try self.b.constU64(0) };
            }
            if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .once_lock_ty) return error.UnsupportedConstruct;
            return try self.emitDefaultValue(ty);
        }
        if (args.len == 0 and std.mem.eql(u8, owner, "Default") and std.mem.eql(u8, last_str, "default"))
            return try self.emitDefaultValue(hint_ty);
        if (args.len == 1 and std.mem.eql(u8, owner, "array") and std.mem.eql(u8, last_str, "from_fn"))
            return try self.lowerArrayTransform(null, args[0], hint_ty);
        const map_ctor = std.mem.eql(u8, owner, "BTreeMap") or std.mem.eql(u8, owner, "HashMap");
        const set_ctor = std.mem.eql(u8, owner, "BTreeSet") or std.mem.eql(u8, owner, "HashSet");
        if ((map_ctor or set_ctor) and args.len == 1 and (std.mem.eql(u8, last_str, "from_iter") or std.mem.eql(u8, last_str, "from"))) {
            const input = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
            if (std.mem.eql(u8, last_str, "from") and self.tctx.types.items(.tag)[input.ty] != .array) return error.UnsupportedConstruct;
            const spec = self.iterators.get(input.val) orelse (try self.iteratorSource(input, false)) orelse return error.UnsupportedConstruct;
            const target = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == (if (map_ctor) typeck.TypeTag.map_ty else .set_ty))
                hint_ty
            else if (map_ctor)
                try self.tctx.internMap(self.gpa, typeck.TY_ERROR, typeck.TY_ERROR)
            else
                try self.tctx.internSet(self.gpa, typeck.TY_ERROR);
            return try self.consumeIterator(spec, .collect, target);
        }
        const reserve_hash = args.len == 1 and std.mem.eql(u8, last_str, "with_capacity") and
            (std.mem.eql(u8, owner, "HashMap") or std.mem.eql(u8, owner, "HashSet"));
        if (reserve_hash or (args.len == 0 and (map_ctor or set_ctor) and
            (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "default"))))
        {
            var ty = hint_ty;
            if (builtin_alias != null) {
                const types = &self.tctx.types;
                const matched = types.items(.tag)[hint_ty] == types.items(.tag)[alias_ty];
                const key = self.collectionArg(types.items(.a)[alias_ty], if (matched) types.items(.a)[hint_ty] else typeck.TY_ERROR);
                ty = if (map_ctor)
                    try self.tctx.internMap(self.gpa, key, self.collectionArg(types.items(.b)[alias_ty], if (matched) types.items(.b)[hint_ty] else typeck.TY_ERROR))
                else
                    try self.tctx.internSet(self.gpa, key);
            }
            if (builtin_alias == null and owner_tok + 2 < segs.toks[segs.len - 1] and self.lexed().tokens.items(.tag)[owner_tok + 2] == .lt) {
                ty = try self.resolveTypeSpan(owner_tok, segs.toks[segs.len - 1] - 1);
            }
            if (ty == typeck.TY_ERROR) ty = if (map_ctor)
                try self.tctx.internMap(self.gpa, typeck.TY_ERROR, typeck.TY_ERROR)
            else
                try self.tctx.internSet(self.gpa, typeck.TY_ERROR);
            if (ty < self.tctx.types.len and (self.tctx.types.items(.tag)[ty] == .map_ty or self.tctx.types.items(.tag)[ty] == .set_ty)) {
                var collection = try self.newBuffer(ty);
                if (reserve_hash) {
                    const count = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return try self.poisonVal()));
                    const inferred = self.tctx.types.items(.a)[ty] == typeck.TY_ERROR or
                        (map_ctor and self.tctx.types.items(.b)[ty] == typeck.TY_ERROR);
                    const stride = try self.b.constU64(if (inferred) 1 else (try self.collectionLayout(ty)).stride);
                    _ = try self.b.call(try self.helper(.vec_reserve_elem), .void, &.{ collection.val, stride, count });
                    if (inferred) collection.pending_stride = .{ .reserve = stride };
                }
                return collection;
            }
        }
        const raw_parts = args.len == 3 and std.mem.eql(u8, owner, "Vec") and std.mem.eql(u8, last_str, "from_raw_parts");
        const deque_ctor = std.mem.eql(u8, owner, "VecDeque");
        const deque_from = deque_ctor and args.len == 1 and std.mem.eql(u8, last_str, "from");
        if ((deque_ctor or std.mem.eql(u8, owner, "Vec")) and
            (std.mem.eql(u8, last_str, "new") or std.mem.eql(u8, last_str, "with_capacity") or
                raw_parts or deque_from or (deque_ctor and std.mem.eql(u8, last_str, "default"))))
        {
            const hinted = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .vec_ty) self.tctx.types.items(.a)[hint_ty] else typeck.TY_ERROR;
            var elem = self.collectionArg(if (builtin_alias != null) self.tctx.types.items(.a)[alias_ty] else typeck.TY_ERROR, hinted);
            if (builtin_alias == null and owner_tok + 2 < segs.toks[segs.len - 1] and self.lexed().tokens.items(.tag)[owner_tok + 2] == .lt) {
                const close = segs.toks[segs.len - 1] - 2;
                const end = close + @as(u32, @intFromBool(self.lexed().tokens.items(.tag)[close] == .shr));
                elem = try self.resolveTypeSpan(owner_tok + 3, end);
                if (raw_parts and end == owner_tok + 4 and std.mem.eql(u8, self.tokSlice(owner_tok + 3), "_")) elem = hinted;
                if (elem == typeck.TY_ERROR and !raw_parts) return error.UnsupportedConstruct;
            }
            if (raw_parts) {
                const ptr_hint = if (elem == typeck.TY_ERROR) typeck.TY_ERROR else try self.tctx.internPtr(self.gpa, elem, true);
                const ptr = try lowerArgument(self, args[0], ptr_hint) orelse return try self.poisonVal();
                if (self.tctx.types.items(.tag)[ptr.ty] != .ptr_mut) return error.UnsupportedConstruct;
                if (elem == typeck.TY_ERROR) elem = self.tctx.types.items(.a)[ptr.ty];
                if (elem == typeck.TY_ERROR) return error.UnsupportedConstruct;
                const len = try self.toScalar(try lowerArgument(self, args[1], typeck.TY_USIZE) orelse return try self.poisonVal());
                const cap = try self.toScalar(try lowerArgument(self, args[2], typeck.TY_USIZE) orelse return try self.poisonVal());
                const slot = try self.emitEntryAlloca(24, 8);
                try self.b.store64(slot, ptr.val, 0);
                try self.b.store64(slot, len, 8);
                try self.b.store64(slot, cap, 16);
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internVec(self.gpa, elem), .val = slot };
            }
            if (deque_from) {
                const source_hint = if (elem == typeck.TY_ERROR) typeck.TY_ERROR else try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false);
                const source = (try lowerArgument(self, args[0], source_hint) orelse return try self.poisonVal());
                const tag = self.tctx.types.items(.tag)[source.ty];
                if (tag != .array and tag != .vec_ty) return error.UnsupportedConstruct;
                const source_elem = self.bufferElem(source.ty);
                if (elem == typeck.TY_ERROR) elem = source_elem;
                if (source_elem != elem and source_elem != typeck.TY_ERROR) return error.UnsupportedConstruct;
                if (tag == .array) return try self.moveBuffer(try self.tctx.internDeque(self.gpa, elem), source);
                if (self.isDeque(source.ty)) return source;
                if (self.tctx.types.items(.b)[source.ty] != 0) return error.UnsupportedConstruct;
                // A Vec already owns a contiguous ring starting at zero.
                var result = try self.newDeque(elem);
                try self.emitCopyBytes(result.val, source.val, 24);
                const zero = try self.b.constU64(0);
                for (0..3) |i| try self.b.store64(source.val, zero, @intCast(i * 8));
                result.pending_stride = source.pending_stride;
                return result;
            }
            var vec = if (deque_ctor) try self.newDeque(elem) else try self.newVec(elem);
            if (args.len == 1) {
                const stride = try self.reserveVec(vec, elem, try self.toScalar((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal())));
                if (FnLowerer.typeHasUnknown(self.tctx, elem)) vec.pending_stride = .{ .reserve = stride };
            }
            return vec;
        }
        if (args.len == 1 and std.mem.eql(u8, owner, "Vec") and
            (std.mem.eql(u8, last_str, "from") or std.mem.eql(u8, last_str, "from_slice")))
            return try self.copyBuffer(try self.tctx.internVec(self.gpa, typeck.TY_U8), (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
        if (args.len == 1 and std.mem.eql(u8, last_str, "unescape_bytes") and
            (std.mem.eql(u8, owner, "Vec") or std.mem.eql(u8, owner, "ByteVec")))
            return try self.transformBytes(.bstr_unescape, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
        if (std.mem.eql(u8, owner, "Clone") and args.len == 1 and std.mem.eql(u8, last_str, "clone")) {
            const arg = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal();
            const tag = self.tctx.types.items(.tag)[arg.ty];
            if (tag != .ref_imm and tag != .ref_mut) return error.UnsupportedConstruct;
            const ty = self.tctx.derefType(arg.ty);
            return try self.emitDeepClone(try self.emitLoadTyped(arg.val, 0, ty), ty);
        }
        if (std.mem.eql(u8, owner, "RefCell") and args.len == 1 and std.mem.eql(u8, last_str, "clone")) {
            const source = try self.loadThroughRefs((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
            if (self.tctx.types.items(.tag)[source.ty] != .mutex_ty or self.tctx.types.items(.b)[source.ty] != 2)
                return error.UnsupportedConstruct;
            return try self.emitDeepClone(source, source.ty);
        }
        if (std.mem.eql(u8, owner, "Weak") and args.len == 1 and std.mem.eql(u8, last_str, "clone")) {
            const weak = try self.loadThroughRefs((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
            if (self.tctx.types.items(.tag)[weak.ty] != .weak_ty) return error.UnsupportedConstruct;
            return try self.emitDeepClone(weak, weak.ty);
        }
        if (std.mem.eql(u8, owner, "Arc") and args.len == 2 and std.mem.eql(u8, last_str, "ptr_eq")) {
            const left = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
            const right = (try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return try self.poisonVal());
            const shared = self.tctx.derefType(left.ty);
            if (self.tctx.types.items(.tag)[shared] != .box_ty or self.tctx.types.items(.b)[shared] != 1 or
                self.tctx.derefType(right.ty) != shared) return error.UnsupportedConstruct;
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, try self.b.load64(left.val, 0), try self.b.load64(right.val, 0)) };
        }
        if ((std.mem.eql(u8, owner, "Arc") or std.mem.eql(u8, owner, "Rc")) and args.len == 1 and
            (std.mem.eql(u8, last_str, "clone") or std.mem.eql(u8, last_str, "strong_count") or std.mem.eql(u8, last_str, "weak_count") or std.mem.eql(u8, last_str, "make_mut") or std.mem.eql(u8, last_str, "downgrade")))
        {
            const arg = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
            const box_ty = self.tctx.derefType(arg.ty);
            const make_mut = std.mem.eql(u8, last_str, "make_mut");
            const ref_tag = self.tctx.types.items(.tag)[arg.ty];
            if ((ref_tag != .ref_mut and (make_mut or ref_tag != .ref_imm)) or
                self.tctx.types.items(.tag)[box_ty] != .box_ty or self.tctx.types.items(.b)[box_ty] != 1)
                return error.UnsupportedConstruct;
            if (std.mem.eql(u8, last_str, "clone")) return try self.emitDeepClone(try self.emitLoadTyped(arg.val, 0, box_ty), box_ty);
            if (isPairType(self.tctx, box_ty)) return error.UnsupportedConstruct;
            const old_ptr = try self.b.load64(arg.val, 0);
            if (std.mem.eql(u8, last_str, "strong_count") or std.mem.eql(u8, last_str, "weak_count")) {
                const weak = std.mem.eql(u8, last_str, "weak_count");
                const count = try self.b.atomicLoad(.u64, try self.b.sub(old_ptr, try self.b.constU64(if (weak) 8 else 16)));
                return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = if (weak) try self.b.sub(count, try self.b.constU64(1)) else count };
            }
            if (std.mem.eql(u8, last_str, "downgrade")) {
                _ = try self.b.atomicRmwAdd(.u64, try self.b.sub(old_ptr, try self.b.constU64(8)), try self.b.constU64(1));
                return .{ .kind = .scalar, .ty = try self.tctx.internWeak(self.gpa, self.tctx.derefType(box_ty)), .val = old_ptr };
            }

            const inner_ty = self.tctx.derefType(box_ty);
            const inner = try self.emitLoadTyped(old_ptr, 0, inner_ty);
            const cloned = try self.emitDeepClone(inner, inner_ty);
            const new_ptr = (try self.boxValue(owner, cloned, box_ty, inner_ty)).val;
            try self.dropValue(.{ .kind = .scalar, .ty = box_ty, .val = old_ptr });
            try self.b.store64(arg.val, new_ptr, 0);
            return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner_ty, true), .val = new_ptr };
        }
        const from_source = std.mem.eql(u8, last_str, "from");
        if ((std.mem.eql(u8, owner, "Box") or std.mem.eql(u8, owner, "Arc") or std.mem.eql(u8, owner, "Rc")) and (from_source or std.mem.eql(u8, last_str, "new")) and args.len == 1) {
            const inner_hint: TypeId = if (builtin_alias != null)
                self.tctx.types.items(.a)[alias_ty]
            else if (from_source and owner_tok + 2 < segs.toks[segs.len - 1] and self.lexed().tokens.items(.tag)[owner_tok + 2] == .lt)
                try self.resolveTypeSpan(owner_tok + 3, segs.toks[segs.len - 1] - 2)
            else if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .box_ty)
                self.tctx.types.items(.a)[hint_ty]
            else
                typeck.TY_ERROR;
            if (from_source) {
                const source_hint = if (self.tctx.types.items(.tag)[inner_hint] == .array) inner_hint else if (inner_hint == typeck.TY_STR)
                    try self.tctx.internRef(self.gpa, inner_hint, false)
                else if (self.tctx.types.items(.tag)[inner_hint] == .slice)
                    try self.tctx.internVec(self.gpa, self.tctx.types.items(.a)[inner_hint])
                else
                    typeck.TY_ERROR;
                return try self.boxSlice((try lowerOwnedArgument(self, args[0], source_hint) orelse return try self.poisonVal()), owner, inner_hint);
            }
            const iv = (try lowerOwnedArgument(self, args[0], if (self.tctx.types.items(.tag)[inner_hint] == .dyn_trait) typeck.TY_ERROR else inner_hint) orelse return try self.poisonVal());
            return try self.boxValue(owner, iv, hint_ty, inner_hint);
        }
        if (args.len == 1 and std.mem.eql(u8, owner, "Ipv6Addr") and from_source) {
            const octets = try self.tctx.internArray(self.gpa, typeck.TY_U8, 16);
            var bytes = try self.lowerExprWithHint(args[0], octets);
            if (bytes.ty == typeck.TY_U128)
                bytes = (try self.integerMethod(bytes, "to_be_bytes", &.{})) orelse return error.UnsupportedConstruct;
            if (bytes.ty != octets or bytes.kind != .agg_ptr) return error.UnsupportedConstruct;
            return try self.emitSnapshot(bytes.val, try self.tctx.internIpv6Addr(self.gpa, self.ws));
        }
        if (args.len == 1 and std.mem.eql(u8, owner, "IpAddr") and std.mem.eql(u8, last_str, "V6")) {
            const ip = try self.lowerExpr(args[0]);
            if (@import("../stdlib.zig").netOwner(self, ip.ty) != .Ipv6Addr) return error.UnsupportedConstruct;
            // Keep both variants one word wide across tuple and call boundaries.
            const ptr = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(16)});
            try self.emitCopyBytes(ptr, ip.val, 16);
            const ty = try self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, owner));
            return .{ .kind = .scalar, .ty = ty, .val = try self.b.bitOr(ptr, try self.b.constU64(1 << 63)) };
        }
        if (args.len == 1 and std.mem.eql(u8, owner, "IpAddr") and std.mem.eql(u8, last_str, "V4")) {
            const net = @import("../stdlib.zig");
            const ip = try self.lowerExpr(args[0]);
            if (net.netOwner(self, ip.ty) != .Ipv4Addr and ip.ty != typeck.TY_U32) return error.UnsupportedConstruct;
            return .{ .kind = .scalar, .ty = try self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, owner)), .val = try net.netWord(self, ip, ip.ty) };
        }
        if (args.len == 1 and std.mem.eql(u8, owner, "SocketAddr") and from_source and a.nodes.items(.tag)[args[0]] == .expr_tuple) {
            const net = @import("../stdlib.zig");
            const parts = a.extra_data.items[a.nodes.items(.lhs)[args[0]]..a.nodes.items(.rhs)[args[0]]];
            if (parts.len != 2) return error.UnsupportedConstruct;
            return try net.socketFromPair(self, parts[0], parts[1]);
        }
        if (std.mem.eql(u8, owner, "Ipv4Addr") and ((args.len == 4 and std.mem.eql(u8, last_str, "new")) or (args.len == 1 and from_source))) return try ipv4Call(self, args);
        if (std.mem.eql(u8, owner, "TcpListener") and args.len == 1 and std.mem.eql(u8, last_str, "bind")) return try tcpCall(self, args, true);
        if (std.mem.eql(u8, owner, "TcpStream") and ((args.len == 1 and std.mem.eql(u8, last_str, "connect")) or (args.len == 2 and std.mem.eql(u8, last_str, "connect_timeout")))) return try tcpCall(self, args, false);
        if (args.len == 1 and std.mem.eql(u8, owner, "UdpSocket") and std.mem.eql(u8, last_str, "bind")) return try @import("../stdlib.zig").udpBind(self, args);
        if (std.mem.eql(u8, owner, "SystemTime")) {
            if (try @import("../stdlib.zig").systemTimeCall(self, last_str, args)) |time| return time;
        }
        if (args.len == 0 and std.mem.eql(u8, owner, "Instant") and std.mem.eql(u8, last_str, "now"))
            return .{ .kind = .scalar, .ty = typeck.TY_INSTANT, .val = try self.nowNanos() };
        if (std.mem.eql(u8, owner, "Duration")) {
            if (try self.durationConstructor(last_str, args)) |duration| return duration;
        }
        if (args.len == 1 and isBorrowedPathConstructor(owner, last_str))
            return try self.borrowedConstructor(owner, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()));
        if (std.mem.eql(u8, owner, "String") or std.mem.eql(u8, owner, "OsString") or std.mem.eql(u8, owner, "PathBuf")) {
            const string = if (std.mem.eql(u8, owner, "String")) try self.tctx.internString(self.gpa) else try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, owner));
            if (std.mem.eql(u8, last_str, "new")) return try self.newBuffer(string);
            const lossy_wide = std.mem.eql(u8, owner, "String") and std.mem.eql(u8, last_str, "from_utf16_lossy");
            if (args.len == 1 and (lossy_wide or (std.mem.eql(u8, owner, "OsString") and std.mem.eql(u8, last_str, "from_wide")))) {
                const slice = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, typeck.TY_U16), false);
                const arg = try lowerArgument(self, args[0], slice) orelse return try self.poisonVal();
                const units = try self.coercePair(arg, slice);
                if (units.kind != .slice or units.ty != slice) return error.UnsupportedConstruct;
                return try fromWide(self, units, string, lossy_wide);
            }
            if (args.len == 1 and std.mem.eql(u8, last_str, "with_capacity")) {
                const cap = (try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return try self.poisonVal());
                const buf = try self.newBuffer(string);
                _ = try self.reserveVec(buf, typeck.TY_U8, try self.toScalar(cap));
                return buf;
            }
            if (args.len == 1 and std.mem.eql(u8, last_str, "from")) {
                const input_buf = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
                if (input_buf.kind == .agg_ptr and std.mem.eql(u8, owner, "PathBuf")) {
                    const os_ty = try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "OsString"));
                    if (input_buf.ty == os_ty) return .{ .kind = .agg_ptr, .ty = string, .val = input_buf.val };
                }
                return try self.copyBuffer(string, input_buf);
            }
            if (args.len == 1 and ((std.mem.eql(u8, owner, "String") and std.mem.eql(u8, last_str, "from_utf8_unchecked")) or
                (std.mem.eql(u8, owner, "OsString") and std.mem.eql(u8, last_str, "from_vec"))))
            {
                // Only String requires a UTF-8 guarantee. Both conversions move the buffer.
                const bytes_ty = try self.tctx.internVec(self.gpa, typeck.TY_U8);
                const vec = (try lowerArgument(self, args[0], bytes_ty) orelse return try self.poisonVal());
                if (vec.ty != bytes_ty or vec.kind != .agg_ptr) return error.UnsupportedConstruct;
                return .{ .kind = .agg_ptr, .ty = string, .val = vec.val };
            }
            if (args.len == 1 and std.mem.eql(u8, owner, "String") and std.mem.eql(u8, last_str, "from_utf8_lossy"))
                return try self.lossyUtf8(try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal())));
            if (args.len == 1 and std.mem.eql(u8, owner, "String") and std.mem.eql(u8, last_str, "from_utf8")) {
                const bytes_ty = try self.tctx.internVec(self.gpa, typeck.TY_U8);
                const vec = (try lowerArgument(self, args[0], bytes_ty) orelse return try self.poisonVal());
                if (vec.ty != bytes_ty or vec.kind != .agg_ptr) return error.UnsupportedConstruct;
                const bytes = try self.coerceToByteSlice(vec);
                const valid = try self.b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ bytes.val, bytes.len });
                const slot = try self.emitEntryAlloca(32, 8);
                try self.b.store64(slot, try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0)), 0);
                // Both variants own the original allocation, including its capacity.
                try self.b.store64(slot, bytes.val, 8);
                try self.b.store64(slot, bytes.len, 16);
                try self.b.store64(slot, try self.b.load64(vec.val, 16), 24);
                const failure = try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "std::string::FromUtf8Error"));
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, string, failure), .val = slot };
            }
        }
    }

    return null;
}

const EnvCall = enum { current_exe, current_dir, home_dir, temp_dir, args, args_os, @"var", var_os, split_paths, join_paths, vars, vars_os, set_var, remove_var };

// Builtin glob expansion in resolve currently covers architecture imports only.
fn envImport(self: *FnLowerer, glob: bool) ?u32 {
    if (self.scope != self.res.file_scopes.items[self.file_id]) return null;
    const ast = &self.ws.files.items(.ast)[self.file_id];
    for (ast.rootItems()) |node| {
        if (ast.nodes.items(.tag)[node] != .item_use) continue;
        const start = ast.nodes.items(.lhs)[node];
        const end = ast.nodes.items(.rhs)[node];
        if (end < start + 6 or !std.mem.eql(u8, self.tokSlice(start), "std") or !std.mem.eql(u8, self.tokSlice(start + 2), "env")) continue;
        if (!glob or (end == start + 6 and std.mem.eql(u8, self.tokSlice(start + 4), "*"))) return start + 2;
    }
    return null;
}

fn envCall(self: *FnLowerer, site: *const CallSite) anyerror!?Val {
    const segs = site.segs;
    const name = if (site.imported_fn) |alias| self.ws.interner.get(alias.name) else site.last_str;
    const op = std.meta.stringToEnum(EnvCall, name) orelse return null;
    var qualified = site.*;
    if (segs.len == 1) {
        if (site.imported_fn) |alias| {
            if (!std.mem.eql(u8, self.ws.interner.get(alias.namespace), "env")) return null;
        } else {
            if (self.ws.interner.lookup(name)) |sym| {
                if (self.lookupLocal(sym) != null or self.lookupBlockUse(sym) != null) return null;
            }
            if (try self.resolveFreeFnItem(segs) != null) return null;
        }
        const owner = envImport(self, site.imported_fn == null) orelse return null;
        qualified.segs.len = 2;
        qualified.segs.toks[1] = segs.toks[0];
        qualified.segs.toks[0] = owner;
        qualified.segs.start = owner;
        qualified.last_str = name;
    } else {
        const ns = if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
        if (!std.mem.eql(u8, ns, "env") or site.scoped_owner != null) return null;
    }
    const args = site.args;
    switch (op) {
        .join_paths => if (args.len == 1) return try @import("../stdlib/process_env.zig").joinPaths(self, try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal()),
        .vars, .vars_os => if (args.len == 0) return try @import("../stdlib/env_vars.zig").variables(self, op == .vars_os),
        .set_var, .remove_var => if (args.len == @as(usize, if (op == .set_var) 2 else 1)) {
            const key = try self.coerceToByteSlice(try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal());
            const value = if (op == .set_var) try self.coerceToByteSlice(try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return try self.poisonVal()) else null;
            return try @import("../stdlib/env_mut.zig").mutate(self, key, value);
        },
        else => if (segs.len == 1) return @import("intrinsics.zig").lowerIntrinsics(self, &qualified, self.lexed().tokens.items(.tag), null),
    }
    return null;
}

// The caller has proved i < input.len. Preserve unpaired surrogates for WTF-8.
pub fn decodeWide(self: *FnLowerer, input: Val, i: root.ValueId) !struct { scalar: root.ValueId, next: root.ValueId } {
    const b = &self.b;
    const first = (try self.emitLoadTyped(try b.gep(input.val, i, 2), 0, typeck.TY_U16)).val;
    const next = try b.add(i, try b.constU64(1));
    // Reuse the final unit since it cannot be both a high and low surrogate.
    const lookahead = try b.select(.u64, try b.cmp(.cmp_ult, next, input.len), next, i);
    const second = (try self.emitLoadTyped(try b.gep(input.val, lookahead, 2), 0, typeck.TY_U16)).val;
    const pair = try b.bitAnd(try self.scalarRange(first, 0xd800, 0xdbff), try self.scalarRange(second, 0xdc00, 0xdfff));
    const high = try b.shl(try b.bitAnd(first, try b.constU64(0x3ff)), try b.constU64(10));
    const low = try b.bitAnd(second, try b.constU64(0x3ff));
    const combined = try b.add(try b.constU64(0x10000), try b.bitOr(high, low));
    return .{ .scalar = try b.select(.u64, pair, combined, first), .next = try b.add(next, pair) };
}

fn fromWide(self: *FnLowerer, input: Val, ty: TypeId, lossy: bool) anyerror!Val {
    const out = try self.newBuffer(ty);
    const b = &self.b;
    const pos = self.allocVarId();
    const check = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(pos, b.current_block, try b.constU64(0));
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.readVar(pos, check);
    try b.branch(try b.cmp(.cmp_ult, i, input.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const unit = try decodeWide(self, input, i);
    const cp = if (lossy) try b.select(.u64, try self.scalarRange(unit.scalar, 0xd800, 0xdfff), try b.constU64(0xfffd), unit.scalar) else unit.scalar;
    try self.pushChar(out, cp);
    try b.writeVar(pos, b.current_block, unit.next);
    try b.jump(check);
    try b.sealBlock(check);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return out;
}
