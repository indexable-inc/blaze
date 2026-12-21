const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const SymId = root.SymId;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const Val = root.Val;
const ensureMonoFnWithConsts = root.ensureMonoFnWithConsts;
const FnLowerer = root.FnLowerer;
const orderingCode = FnLowerer.orderingCode;
const FpCategory = FnLowerer.FpCategory;
const AtomicOrdering = FnLowerer.AtomicOrdering;
const interrupted_code = FnLowerer.interrupted_code;
const write_zero_code = FnLowerer.write_zero_code;
const other_code = FnLowerer.other_code;
const invalid_data_code = FnLowerer.invalid_data_code;
const inferCallType = FnLowerer.inferCallType;
const primitiveFromName = root.primitiveFromName;

pub fn tupleConstructorType(self: *FnLowerer, name: []const u8, hint_ty: TypeId) Allocator.Error!TypeId {
    const ctor_sym = try self.ws.interner.intern(self.gpa, name);
    return if (std.mem.eql(u8, name, "Self"))
        self.self_ty
    else if (self.lookupBlockUse(ctor_sym) orelse self.res.scopedType(self.scope, ctor_sym) orelse self.res.lookupType(ctor_sym)) |type_item|
        self.constructorType(type_item, hint_ty)
    else
        typeck.TY_ERROR;
}

pub fn constructorType(self: *FnLowerer, item: ItemId, hint_ty: TypeId) TypeId {
    for ([_]TypeId{ hint_ty, self.self_ty }) |candidate| {
        if (candidate < self.tctx.types.len and self.tctx.types.items(.tag)[candidate] == .struct_ty and
            self.tctx.structs.items(.item_id)[self.tctx.types.items(.a)[candidate]] == item)
            return candidate;
    }
    return self.tctx.item_to_type.get(item) orelse typeck.TY_ERROR;
}

const ImportedVariant = struct { enum_ty: TypeId, vloc: typeck.EnumVariantLoc };

// Named variants have no ItemId in the resolver. Resolve the enum prefix
// in the declaring scope, then look up only the requested leaf in that enum.
fn variantInUses(comptime Result: type, self: *FnLowerer, scope: resolve.ScopeId, block: NodeIndex, items: []const NodeIndex, sym: SymId) ?Result {
    const a = &self.ws.files.items(.ast)[self.file_id];
    const tags = self.lexed().tokens.items(.tag);
    for (items) |node| {
        const item = if (a.nodes.items(.tag)[node] == .stmt_item) a.nodes.items(.lhs)[node] else node;
        if (item == parser.null_node or a.nodes.items(.tag)[item] != .item_use or a.cfg_disabled_nodes.contains(item) or (!self.ws.include_tests and a.cfg_test_nodes.contains(item))) continue;
        const start = a.nodes.items(.lhs)[item];
        const end = a.nodes.items(.rhs)[item];
        var head = start;
        while (head + 2 < end and tags[head + 1] == .colon_colon) : (head += 2) {
            const grouped = tags[head + 2] == .l_brace;
            if (!grouped and head + 3 < end and tags[head + 3] == .colon_colon) continue;
            var leaf = head + 2 + @as(u32, @intFromBool(grouped));
            while (leaf < end and tags[leaf] != .r_brace) {
                const renamed = leaf + 2 < end and tags[leaf + 1] == .kw_as;
                const binding = if (renamed) leaf + 2 else leaf;
                if (Result == FnLowerer.BoundTag) {
                    if (tags[leaf] == .star and head == start + 4 and (std.mem.eql(u8, self.tokSlice(start), "std") or std.mem.eql(u8, self.tokSlice(start), "core")) and std.mem.eql(u8, self.tokSlice(start + 2), "ops") and std.mem.eql(u8, self.tokSlice(head), "Bound"))
                        return std.meta.stringToEnum(Result, self.ws.interner.get(sym));
                } else if (std.mem.eql(u8, self.tokSlice(binding), self.ws.interner.get(sym))) {
                    const owner = self.ws.interner.lookup(self.tokSlice(head)) orelse break;
                    const local = if (head == start) self.res.blockType(self.file_id, block, owner) else null;
                    const id = local orelse self.res.pathItem(self.ws, self.file_id, scope, start, head, owner, null) orelse break;
                    const ty = self.tctx.item_to_type.get(id) orelse break;
                    const name = self.ws.interner.lookup(self.tokSlice(leaf)) orelse break;
                    const loc = self.tctx.lookupEnumVariant(ty, name) orelse break;
                    return .{ .enum_ty = ty, .vloc = loc };
                }
                if (!grouped or binding + 1 >= end or tags[binding + 1] != .comma) break;
                leaf = binding + 2;
            }
            break;
        }
    }
    return null;
}

pub fn namedVariant(self: *FnLowerer, sym: SymId) ?ImportedVariant {
    return importedVariant(ImportedVariant, self, sym);
}

pub fn importedBound(self: *FnLowerer, sym: SymId) ?FnLowerer.BoundTag {
    if (self.lookupBlockUse(sym) orelse self.res.lookupInScope(self.scope, sym)) |_| return null;
    if (self.localSubst().lookupBlockBuiltin(sym) orelse self.res.lookupBuiltinAlias(self.scope, sym)) |alias| {
        if (std.mem.eql(u8, self.ws.interner.get(alias.namespace), "Bound")) return std.meta.stringToEnum(FnLowerer.BoundTag, self.ws.interner.get(alias.name));
        return null;
    }
    if (std.meta.stringToEnum(FnLowerer.BoundTag, self.ws.interner.get(sym)) == null) return null;
    return importedVariant(FnLowerer.BoundTag, self, sym);
}

fn importedVariant(comptime Result: type, self: *FnLowerer, sym: SymId) ?Result {
    const a = &self.ws.files.items(.ast)[self.file_id];
    var block = self.subst.block;
    while (block != parser.null_node and block < a.nodes.len and a.nodes.items(.tag)[block] == .expr_block) {
        if (variantInUses(Result, self, self.scope, block, a.extra_data.items[a.nodes.items(.lhs)[block]..a.nodes.items(.rhs)[block]], sym)) |found| return found;
        block = self.res.block_parents.get(.{ .file = self.file_id, .node = block }) orelse break;
    }
    var scope = self.scope;
    while (scope != self.res.file_scopes.items[self.file_id]) {
        const module = self.res.module_items.get(scope) orelse return null;
        if (self.res.items.items(.file_id)[module] != self.file_id) return null;
        const node = self.res.items.items(.ast_node)[module];
        if (node == parser.null_node or a.nodes.items(.tag)[node] != .item_mod or a.nodes.items(.rhs)[node] == parser.null_node) return null;
        const items = a.extra_data.items[a.nodes.items(.lhs)[node]..a.nodes.items(.rhs)[node]];
        if (variantInUses(Result, self, scope, parser.null_node, items, sym)) |found| return found;
        const tags = self.lexed().tokens.items(.tag);
        for (items) |item| {
            if (a.nodes.items(.tag)[item] != .item_use) continue;
            const start = a.nodes.items(.lhs)[item];
            if (a.nodes.items(.rhs)[item] == start + 4 and tags[start] == .kw_super and tags[start + 1] == .colon_colon and tags[start + 2] == .star) break;
        } else return null;
        scope = self.res.scope_parent.get(scope) orelse return null;
    }
    return variantInUses(Result, self, scope, parser.null_node, a.rootItems(), sym);
}

pub fn scopedVariant(self: *FnLowerer, sym: SymId) ?ImportedVariant {
    if (namedVariant(self, sym)) |found| return found;
    const found = self.lookupScopedEnumVariant(sym) orelse return null;
    return .{ .enum_ty = found.enum_ty, .vloc = found.vloc };
}

fn targetConstant(self: *FnLowerer, name: []const u8) !?Val {
    const cfg = &self.ws.files.items(.ast)[self.file_id].cfg_env;
    const bytes = if (std.mem.eql(u8, name, "ARCH")) cfg.target_arch else if (std.mem.eql(u8, name, "OS")) cfg.target_os else return null;
    return try self.literalBytes(bytes, try self.tctx.internRef(self.gpa, typeck.TY_STR, false));
}

pub fn lowerPathExpr(self: *FnLowerer, path_node: NodeIndex, start_tok: u32, end_tok: u32, hint_ty: TypeId) !Val {
    return lowerPathForAccess(self, path_node, start_tok, end_tok, hint_ty, .value);
}

pub fn lowerPathForAccess(self: *FnLowerer, path_node: NodeIndex, start_tok: u32, end_tok: u32, hint_ty: TypeId, access: @import("../demand_lower.zig").Access) !Val {
    // Macro expansion can leave a standalone $crate:: qualifier before
    // a nested macro or an empty expansion. It has no value of its own.
    const tags = self.lexed().tokens.items(.tag);
    if (start_tok > 0 and start_tok + 2 < tags.len and tags[start_tok - 1] == .dollar and
        tags[start_tok] == .kw_crate and tags[start_tok + 1] == .colon_colon and
        (tags[start_tok + 2] == .dollar or tags[start_tok + 2] == .r_brace or
            (start_tok + 3 < tags.len and tags[start_tok + 3] == .bang and end_tok <= start_tok + 2)))
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    const segs = self.collectPathSegments(start_tok, end_tok);
    if (segs.len == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };

    const last_str = self.tokSlice(segs.toks[segs.len - 1]);

    if (segs.len >= 2) {
        const family_name = self.tokSlice(segs.toks[segs.len - 2]);
        const loopback = std.mem.eql(u8, last_str, "LOCALHOST");
        if (loopback or std.mem.eql(u8, last_str, "UNSPECIFIED")) {
            if (std.mem.eql(u8, family_name, "Ipv4Addr")) {
                const sym = try self.ws.interner.intern(self.gpa, "$net::Ipv4Addr");
                const ip_ty = blk: {
                    for (self.tctx.types.items(.tag), 0..) |tag, i| {
                        if (tag == .struct_ty and self.tctx.structNameSym(@intCast(i)) == sym) break :blk @as(TypeId, @intCast(i));
                    }
                    break :blk try self.tctx.createAnonStruct(self.gpa, sym, &.{try self.ws.interner.intern(self.gpa, "ip")}, &.{typeck.TY_U32});
                };
                const ip_slot = try self.emitEntryAlloca(4, 4);
                try self.b.store32(ip_slot, try self.b.constU64(if (loopback) 0x0100007f else 0), 0);
                return .{ .kind = .agg_ptr, .ty = ip_ty, .val = ip_slot };
            }
            if (std.mem.eql(u8, family_name, "Ipv6Addr")) {
                const ip_ty = try self.tctx.internIpv6Addr(self.gpa, self.ws);
                const ip_slot = try self.zeroedSlot(ip_ty);
                if (loopback) try self.b.store8(ip_slot, try self.b.constU64(1), 15);
                return .{ .kind = .agg_ptr, .ty = ip_ty, .val = ip_slot };
            }
        }
    }

    const imported_consts = if (self.importedOwner(segs)) |alias|
        std.mem.eql(u8, self.ws.interner.get(alias.namespace), "env") and std.mem.eql(u8, self.ws.interner.get(alias.name), "consts")
    else
        false;
    if (imported_consts or (segs.len == 4 and std.mem.eql(u8, self.tokSlice(segs.toks[0]), "std") and
        std.mem.eql(u8, self.tokSlice(segs.toks[1]), "env") and std.mem.eql(u8, self.tokSlice(segs.toks[2]), "consts")))
    {
        if (try targetConstant(self, last_str)) |value| return value;
    }

    if (self.stdPathMember(segs)) |member| switch (member) {
        .MAIN_SEPARATOR => return .{ .kind = .scalar, .ty = typeck.TY_CHAR, .val = try self.b.constU64('/') },
        .MAIN_SEPARATOR_STR => return self.literalBytes("/", try self.tctx.internRef(self.gpa, typeck.TY_STR, false)),
        .is_separator => return .{
            .kind = .scalar,
            .ty = try self.tctx.internFnPtr(self.gpa, typeck.TY_BOOL, &.{typeck.TY_CHAR}),
            .val = try self.b.fnPtr(try self.helper(.path_separator)),
        },
        .absolute => return error.UnsupportedConstruct,
    };

    if (segs.len >= 2) {
        const imported_owner = self.importedOwner(segs);
        const owner_name = if (imported_owner) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
        if (std.mem.eql(u8, owner_name, "Bound") and std.mem.eql(u8, last_str, "Unbounded") and try self.scopedOwner(segs) == null) {
            const hint = try self.variantHint(segs, end_tok, hint_ty, .enum_ty, null);
            return self.emitBound(self.tctx.boundElem(hint) orelse typeck.TY_ERROR, .Unbounded, null);
        }
        if (std.mem.eql(u8, owner_name, "FpCategory") and try self.scopedOwner(segs) == null) {
            if (std.meta.stringToEnum(FpCategory, last_str)) |category|
                return .{ .kind = .scalar, .ty = typeck.TY_FP_CATEGORY, .val = try self.b.constU64(@backingInt(category)) };
        }
        if (std.mem.eql(u8, owner_name, "Ordering") and try self.scopedOwner(segs) == null) {
            const module = if (imported_owner) |alias| self.ws.interner.get(alias.namespace) else if (segs.len >= 3) self.tokSlice(segs.toks[segs.len - 3]) else "";
            if (!std.mem.eql(u8, module, "cmp")) {
                if (std.meta.stringToEnum(AtomicOrdering, last_str)) |order|
                    return .{ .kind = .scalar, .ty = typeck.TY_ATOMIC_ORDERING, .val = try self.b.constU64(@backingInt(order)) };
            }
            if (std.mem.eql(u8, module, "atomic")) return error.UnsupportedConstruct;
            if (orderingCode(last_str)) |code|
                return .{ .kind = .scalar, .ty = typeck.TY_ORDERING, .val = try self.b.constU64(code) };
        }
        if (std.mem.eql(u8, last_str, "ZERO") and std.mem.eql(u8, owner_name, "Duration") and try self.scopedOwner(segs) == null)
            return .{ .kind = .scalar, .ty = typeck.TY_DURATION, .val = try self.b.constU64(0) };
        // fmt::Result represents the fieldless fmt::Error payload as i64.
        if (std.mem.eql(u8, owner_name, "fmt") and std.mem.eql(u8, last_str, "Error") and try self.scopedOwner(segs) == null)
            return .{ .kind = .scalar, .ty = typeck.TY_I64, .val = try self.b.constU64(0) };
        if (std.mem.eql(u8, owner_name, "ErrorKind") and try self.scopedOwner(segs) == null) {
            const kinds = std.StaticStringMap(u64).initComptime(.{
                .{ "NotFound", 2 }, // ENOENT
                .{ "Interrupted", interrupted_code }, // EINTR
                .{ "Deadlock", 11 }, // EDEADLK
                .{ "OutOfMemory", 12 }, // ENOMEM
                .{ "PermissionDenied", 13 }, // EACCES
                .{ "AlreadyExists", 17 }, // EEXIST
                .{ "CrossesDevices", 18 }, // EXDEV
                .{ "NotADirectory", 20 }, // ENOTDIR
                .{ "IsADirectory", 21 }, // EISDIR
                .{ "InvalidInput", 22 }, // EINVAL
                .{ "BrokenPipe", 32 }, // EPIPE
                .{ "WouldBlock", 35 }, // EAGAIN
                .{ "Unsupported", 45 }, // ENOTSUP
                .{ "AddrInUse", 48 }, // EADDRINUSE
                .{ "AddrNotAvailable", 49 }, // EADDRNOTAVAIL
                .{ "ConnectionAborted", 53 }, // ECONNABORTED
                .{ "ConnectionReset", 54 }, // ECONNRESET
                .{ "NotConnected", 57 }, // ENOTCONN
                .{ "TimedOut", 60 }, // ETIMEDOUT
                .{ "ConnectionRefused", 61 }, // ECONNREFUSED
                .{ "DirectoryNotEmpty", 66 }, // ENOTEMPTY
                .{ "WriteZero", write_zero_code },
                .{ "Other", other_code },
                .{ "InvalidData", invalid_data_code },
                .{ "UnexpectedEof", invalid_data_code - 1 },
            });
            if (kinds.get(last_str)) |value| return .{ .kind = .scalar, .ty = typeck.TY_I64, .val = try self.b.constU64(value) };
        }
        if (segs.len >= 3 and std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "consts")) {
            if (primitiveFromName(self.tokSlice(segs.toks[segs.len - 3]))) |ty| {
                if (ty == typeck.TY_F32 or ty == typeck.TY_F64) {
                    const cval: ?f64 = if (std.mem.eql(u8, last_str, "LN_2"))
                        std.math.ln2
                    else if (std.mem.eql(u8, last_str, "LN_10"))
                        std.math.ln10
                    else if (std.mem.eql(u8, last_str, "PI"))
                        std.math.pi
                    else if (std.mem.eql(u8, last_str, "TAU"))
                        std.math.tau
                    else if (std.mem.eql(u8, last_str, "E"))
                        std.math.e
                    else if (std.mem.eql(u8, last_str, "SQRT_2"))
                        std.math.sqrt2
                    else if (std.mem.eql(u8, last_str, "LOG2_E"))
                        std.math.log2e
                    else if (std.mem.eql(u8, last_str, "LOG10_E"))
                        std.math.log10e
                    else
                        null;
                    if (cval) |v| {
                        const out_v: f64 = if (ty == typeck.TY_F32) @as(f64, @as(f32, @floatCast(v))) else v;
                        return .{ .kind = .scalar, .ty = ty, .val = try self.b.constU64(@bitCast(out_v)) };
                    }
                }
            }
        }
    }

    // Single-segment local variable, const generic param, scoped const, glob enum variant, or Option::None.

    if (segs.len == 1) {
        const sym = try self.ws.interner.intern(self.gpa, last_str);
        if (self.lookupLocal(sym)) |loc| {
            return self.readLocal(loc);
        }
        if (self.subst.lookupConst(sym)) |cval| {
            return .{ .kind = .scalar, .ty = if (self.tctx.isInt(hint_ty)) hint_ty else typeck.TY_USIZE, .val = try self.b.constU64(cval) };
        }
        if (self.lookupScopedConst(sym)) |c_item| {
            return self.lowerItemAccess(c_item, access, typeck.TY_ERROR);
        }
        if (importedBound(self, sym) == .Unbounded) return self.emitBound(self.tctx.boundElem(hint_ty) orelse typeck.TY_ERROR, .Unbounded, null);
        if (scopedVariant(self, sym)) |found| {
            return self.emitEnumVariant(found.enum_ty, found.vloc, &.{});
        }
        if (self.localSubst().lookupBlockBuiltin(sym) orelse self.res.lookupBuiltinAlias(self.scope, sym)) |alias| {
            const ns_name = self.ws.interner.get(alias.namespace);
            const item_name = self.ws.interner.get(alias.name);
            if (std.mem.eql(u8, ns_name, "consts")) {
                if (try targetConstant(self, item_name)) |value| return value;
            } else if (std.mem.eql(u8, ns_name, "Ordering")) {
                if (std.meta.stringToEnum(AtomicOrdering, item_name)) |order|
                    return .{ .kind = .scalar, .ty = typeck.TY_ATOMIC_ORDERING, .val = try self.b.constU64(@backingInt(order)) };
                if (orderingCode(item_name)) |code|
                    return .{ .kind = .scalar, .ty = typeck.TY_ORDERING, .val = try self.b.constU64(code) };
            } else if (std.mem.eql(u8, ns_name, "FpCategory")) {
                if (std.meta.stringToEnum(FpCategory, item_name)) |category|
                    return .{ .kind = .scalar, .ty = typeck.TY_FP_CATEGORY, .val = try self.b.constU64(@backingInt(category)) };
            }
        }
    }

    // A module-qualified value belongs to that module, even when a type
    // elsewhere has the same name and defines an associated constant.
    const qualifier_scope = if (segs.len >= 2) try self.moduleScope(segs.toks[0 .. segs.len - 1]) else null;
    if (qualifier_scope) |scope| {
        const sym = try self.ws.interner.intern(self.gpa, last_str);
        if (self.res.lookupInScope(scope, sym)) |item| {
            const kind = self.res.items.items(.kind)[item];
            if (kind == .const_def or kind == .static_def) return self.lowerItemAccess(item, access, typeck.TY_ERROR);
        }
    }

    // Qualified associated constants & unit enum variants: `u64::MAX`, `Self::MAX`, `Hasher::PRIME`, `Option::None`, `LineTerminatorImp::CRLF`.
    if (segs.len >= 2) {
        const prev_str = self.tokSlice(segs.toks[segs.len - 2]);
        if (std.mem.eql(u8, last_str, "None")) {
            const ty = try self.resolveTypeSpan(segs.start, segs.toks[segs.len - 1] - 1);
            if (self.tctx.types.items(.tag)[ty] == .option_ty)
                return self.emitOptionNone(try self.variantHint(segs, end_tok, hint_ty, .option_ty, null));
        }
        const prim_ty_opt: ?TypeId = blk: {
            const ty = owner: {
                if (std.mem.eql(u8, prev_str, "Self")) break :owner self.self_ty;
                if (std.mem.eql(u8, prev_str, "char")) break :owner typeck.TY_CHAR;
                if (primitiveFromName(prev_str)) |p| break :owner p;
                const psym = try self.ws.interner.intern(self.gpa, prev_str);
                if (segs.len == 2) {
                    if (self.localSubst().lookup(psym)) |st| break :owner st;
                }
                const item = try self.scopedOwner(segs) orelse break :blk null;
                if (self.res.items.items(.kind)[item] != .type_alias) break :blk null;
                break :owner try self.resolveTypeSpan(segs.start, segs.toks[segs.len - 1] - 1);
            };
            break :blk if (ty == typeck.TY_CHAR or self.tctx.isInt(ty) or self.tctx.isFloat(ty)) ty else null;
        };
        if (prim_ty_opt) |pty| {
            inline for (.{ f32, f64 }, .{ typeck.TY_F32, typeck.TY_F64 }) |F, float_ty| {
                if (pty == float_ty) {
                    const value: ?F = if (std.mem.eql(u8, last_str, "NAN"))
                        std.math.nan(F)
                    else if (std.mem.eql(u8, last_str, "MAX"))
                        std.math.floatMax(F)
                    else if (std.mem.eql(u8, last_str, "MIN"))
                        -std.math.floatMax(F)
                    else if (std.mem.eql(u8, last_str, "INFINITY"))
                        std.math.inf(F)
                    else if (std.mem.eql(u8, last_str, "NEG_INFINITY"))
                        -std.math.inf(F)
                    else if (std.mem.eql(u8, last_str, "EPSILON"))
                        std.math.floatEps(F)
                    else if (std.mem.eql(u8, last_str, "MIN_POSITIVE"))
                        std.math.floatMin(F)
                    else
                        null;
                    if (value) |v| return .{ .kind = .scalar, .ty = pty, .val = try self.b.constU64(@bitCast(@as(f64, v))) };
                }
            }
            if (self.tctx.isInt(pty) and std.mem.eql(u8, last_str, "BITS")) {
                return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(self.tctx.layoutOf(pty).size * 8) };
            }
            if (self.tctx.isFloat(pty)) {
                const is_f64 = pty == typeck.TY_F64;
                if (std.mem.eql(u8, last_str, "MANTISSA_DIGITS")) return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(if (is_f64) 53 else 24) };
                if (std.mem.eql(u8, last_str, "DIGITS")) return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(if (is_f64) 15 else 6) };
                if (std.mem.eql(u8, last_str, "RADIX")) return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(2) };
                if (std.mem.eql(u8, last_str, "MIN_EXP")) return .{ .kind = .scalar, .ty = typeck.TY_I32, .val = try self.b.constU64(@bitCast(@as(i64, if (is_f64) -1021 else -125))) };
                if (std.mem.eql(u8, last_str, "MAX_EXP")) return .{ .kind = .scalar, .ty = typeck.TY_I32, .val = try self.b.constU64(if (is_f64) 1024 else 128) };
                if (std.mem.eql(u8, last_str, "MIN_10_EXP")) return .{ .kind = .scalar, .ty = typeck.TY_I32, .val = try self.b.constU64(@bitCast(@as(i64, if (is_f64) -307 else -37))) };
                if (std.mem.eql(u8, last_str, "MAX_10_EXP")) return .{ .kind = .scalar, .ty = typeck.TY_I32, .val = try self.b.constU64(if (is_f64) 308 else 38) };
                if (std.mem.eql(u8, last_str, "BITS")) return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(if (is_f64) 64 else 32) };
            }
            if (std.mem.eql(u8, last_str, "MAX")) {
                if (self.tctx.isInt128(pty)) {
                    const signed = pty == typeck.TY_I128;
                    return self.const128(pty, if (signed) (1 << 127) - 1 else std.math.maxInt(u128));
                }
                const max_v: u64 = switch (pty) {
                    typeck.TY_CHAR => 0x10FFFF,
                    typeck.TY_U8 => std.math.maxInt(u8),
                    typeck.TY_U16 => std.math.maxInt(u16),
                    typeck.TY_U32 => std.math.maxInt(u32),
                    typeck.TY_U64, typeck.TY_USIZE => std.math.maxInt(u64),
                    typeck.TY_I8 => @intCast(std.math.maxInt(i8)),
                    typeck.TY_I16 => @intCast(std.math.maxInt(i16)),
                    typeck.TY_I32 => @intCast(std.math.maxInt(i32)),
                    typeck.TY_I64, typeck.TY_ISIZE => @intCast(std.math.maxInt(i64)),
                    else => std.math.maxInt(u64),
                };
                return .{ .kind = .scalar, .ty = pty, .val = try self.b.constU64(max_v) };
            }
            if (std.mem.eql(u8, last_str, "MIN")) {
                if (self.tctx.isInt128(pty)) {
                    const signed = pty == typeck.TY_I128;
                    return self.const128(pty, if (signed) 1 << 127 else 0);
                }
                const min_v: u64 = switch (pty) {
                    typeck.TY_CHAR => 0,
                    typeck.TY_I8 => @bitCast(@as(i64, std.math.minInt(i8))),
                    typeck.TY_I16 => @bitCast(@as(i64, std.math.minInt(i16))),
                    typeck.TY_I32 => @bitCast(@as(i64, std.math.minInt(i32))),
                    typeck.TY_I64, typeck.TY_ISIZE => @bitCast(@as(i64, std.math.minInt(i64))),
                    else => 0,
                };
                return .{ .kind = .scalar, .ty = pty, .val = try self.b.constU64(min_v) };
            }
        }

        // Associated const `Owner::CONST` or `Self::CONST` (e.g. `Hasher::OFFSET_BASIS`, `Hasher::PRIME`)!
        const owner_sym: SymId = if (std.mem.eql(u8, prev_str, "Self"))
            self.tctx.structNameSym(self.self_ty) orelse .empty
        else
            try self.ws.interner.intern(self.gpa, prev_str);
        const const_sym = try self.ws.interner.intern(self.gpa, last_str);
        const is_self = segs.len == 2 and std.mem.eql(u8, prev_str, "Self");
        const receiver = if (is_self) self.self_ty else if (segs.len == 2) self.localSubst().lookup(owner_sym) orelse typeck.TY_ERROR else typeck.TY_ERROR;
        // Slice impls are indexed by the resolver's structural owner, not
        // a nominal item. Keep the concrete type for Self in the initializer.
        if (receiver != typeck.TY_ERROR and receiver < self.tctx.types.len) {
            const slice = self.tctx.types.items(.tag)[receiver] == .slice;
            if (slice or receiver == typeck.TY_SLICE_U8) {
                const bytes = receiver == typeck.TY_SLICE_U8 or self.tctx.types.items(.a)[receiver] == typeck.TY_U8;
                if (self.ws.interner.lookup(if (bytes) "[u8]" else "slice")) |symbol| {
                    if (self.res.lookupAssocConstWithTraits(self.ws, null, symbol, const_sym)) |item|
                        return self.lowerItemAccess(item, .value, receiver);
                }
            }
        }
        if (try self.lowerAssociatedConst(segs, owner_sym, const_sym)) |value| return value;

        if (is_self) {
            // Default methods carry an implicit Self: DeclaringTrait bound.
            if (self.item_id != root.NONE and receiver != typeck.TY_ERROR) {
                const trait_name = self.res.items.items(.trait_name)[self.item_id];
                if (trait_name != .empty) {
                    if (self.res.lookupAssocConstWithTraits(self.ws, null, trait_name, const_sym)) |item|
                        return self.lowerItemAccess(item, .value, receiver);
                }
            }
            if (self.tctx.lookupEnumVariant(self.self_ty, const_sym)) |variant|
                return self.emitEnumVariant(self.self_ty, variant, &.{});
        }

        // Unit enum variant `EnumName::Variant` (e.g. `LineTerminatorImp::CRLF`)!
        if (try self.scopedOwner(segs) orelse (if (segs.len == 2 and !self.explicitStdOwner(segs)) self.res.lookupType(owner_sym) else null)) |type_item| {
            if (self.tctx.item_to_type.get(type_item)) |ety| {
                if (ety < self.tctx.types.len and self.tctx.types.items(.tag)[ety] == .enum_ty) {
                    if (self.tctx.lookupEnumVariant(ety, const_sym)) |vloc| {
                        return self.emitEnumVariant(ety, vloc, &.{});
                    }
                }
            }
        }
    }

    // Preserve explicit implementations and evaluate only concrete owners.
    // Core may be either a builtin namespace or a loaded dependency.
    const Property = enum { SIZE, ALIGN, IS_ZST, MAX_SLICE_LEN, LAYOUT };
    if (std.meta.stringToEnum(Property, last_str)) |property| sized: {
        const trait_sym = self.ws.interner.lookup("SizedTypeProperties") orelse break :sized;
        if (self.lookupBlockUse(trait_sym) orelse self.res.lookupInScope(self.scope, trait_sym)) |item| {
            const core_scope = self.res.externalScope(self.ws, self.file_id, self.ws.interner.lookup("core") orelse break :sized) orelse break :sized;
            const mem = self.res.lookupInScope(core_scope, self.ws.interner.lookup("mem") orelse break :sized) orelse break :sized;
            const scope = self.res.mod_scopes.get(mem) orelse break :sized;
            if (self.res.lookupInScope(scope, trait_sym) != item) break :sized;
        } else {
            const imported = self.localSubst().lookupBlockBuiltin(trait_sym) orelse
                self.res.lookupBuiltinAlias(self.scope, trait_sym) orelse break :sized;
            if (imported.name != trait_sym or !std.mem.eql(u8, self.ws.interner.get(imported.namespace), "mem")) break :sized;
        }
        const ty = if (segs.len >= 2)
            try self.associatedOwner(segs, try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[segs.len - 2])))
        else blk: {
            // <T as SizedTypeProperties>::CONST has a single outer path segment.
            const leaf = segs.toks[0];
            if (tags[start_tok] != .lt or leaf < start_tok + 6 or tags[leaf - 4] != .kw_as or
                !std.mem.eql(u8, self.tokSlice(leaf - 3), "SizedTypeProperties")) break :sized;
            break :blk try self.resolveTypeSpan(start_tok + 1, leaf - 4);
        };
        if (ty >= self.tctx.types.len or FnLowerer.typeHasUnknown(self.tctx, ty) or ty == typeck.TY_STR or ty == typeck.TY_SLICE_U8) break :sized;
        switch (self.tctx.types.items(.tag)[ty]) {
            .generic_param, .type_var, .slice, .dyn_trait => break :sized,
            else => {},
        }
        const layout = self.tctx.layoutOf(ty);
        const value: u64 = switch (property) {
            .SIZE => layout.size,
            .ALIGN => layout.@"align",
            .IS_ZST => @intFromBool(layout.size == 0),
            .MAX_SLICE_LEN => if (layout.size == 0) std.math.maxInt(u64) else @as(u64, std.math.maxInt(i64)) / layout.size,
            .LAYOUT => {
                const alloc_ty = try self.tctx.internAllocLayout(self.gpa, self.ws);
                const slot = try self.emitEntryAlloca(self.tctx.layoutOf(alloc_ty).size, 8);
                try self.b.store64(slot, try self.b.constU64(layout.size), 0);
                try self.b.store64(slot, try self.b.constU64(layout.@"align"), 8);
                return .{ .kind = .agg_ptr, .ty = alloc_ty, .val = slot };
            },
        };
        return .{ .kind = .scalar, .ty = if (property == .IS_ZST) typeck.TY_BOOL else typeck.TY_USIZE, .val = try self.b.constU64(value) };
    }

    // Resolve the value constructor in the declaration scope. Empty tuple
    // and braced structs have the same layout but no bare value.
    const unit_item: ?ItemId = blk: {
        if (segs.len == 1 and std.mem.eql(u8, last_str, "Self")) {
            if (self.self_ty >= self.tctx.types.len or self.tctx.types.items(.tag)[self.self_ty] != .struct_ty) break :blk null;
            break :blk self.tctx.structs.items(.item_id)[self.tctx.types.items(.a)[self.self_ty]];
        }
        const sym = try self.ws.interner.intern(self.gpa, last_str);
        if (segs.len == 1) break :blk self.lookupBlockUse(sym) orelse self.res.scopedType(self.scope, sym);
        const scope = qualifier_scope orelse break :blk null;
        break :blk self.res.scopedType(scope, sym);
    };
    if (unit_item) |item| {
        if (self.isUnitStruct(item)) {
            const sty = self.constructorType(item, hint_ty);
            if (sty == typeck.TY_ERROR) return error.UnsupportedConstruct;
            const layout = self.tctx.layoutOf(sty);
            return .{ .kind = .agg_ptr, .ty = sty, .val = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align") };
        }
    }

    if (std.mem.eql(u8, last_str, "PhantomData") and
        (segs.len == 1 or std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 2]), "marker")))
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    if (segs.len == 1 and std.mem.eql(u8, last_str, "None")) return self.emitOptionNone(try self.variantHint(segs, end_tok, hint_ty, .option_ty, null));
    var fn_item = try self.resolveFreeFnItem(segs);
    var owner_ty: TypeId = typeck.TY_ERROR;
    if (fn_item == null) {
        if (try self.associatedPathMethod(segs)) |method| {
            fn_item = method.item;
            owner_ty = method.ty;
        }
    }
    if (fn_item) |item| {
        const fi = self.res.items.items(.file_id)[item];
        const node = self.res.items.items(.ast_node)[item];
        const gparams = try typeck.extractFnGenericParams(self.gpa, self.ws, fi, node);
        var type_args: [4]TypeId = @splat(typeck.TY_ERROR);
        var const_args: [4]u64 = @splat(0);
        if (gparams.len != 0) {
            var has_const_arg: [4]bool = @splat(false);
            try self.parseFnArgs(gparams, self.pathTurbofish(segs, end_tok), &type_args, &const_args, &has_const_arg);
            var nt: usize = 0;
            var nc: usize = 0;
            for (0..gparams.len) |i| {
                if (gparams.is_const[i]) {
                    if (nc >= const_args.len or !has_const_arg[nc]) return error.UnsupportedConstruct;
                    nc += 1;
                } else {
                    if (nt >= type_args.len) return error.UnsupportedConstruct;
                    nt += 1;
                }
            }
            const tc = self.tctx;
            if (std.mem.indexOfScalar(TypeId, type_args[0..nt], typeck.TY_ERROR) != null and
                hint_ty < tc.types.len and tc.types.items(.tag)[hint_ty] == .fn_ptr)
            {
                const sig = tc.fn_sigs.get(item) orelse return error.UnsupportedConstruct;
                const params = tc.fnSigParams(sig);
                if (params.len != tc.types.items(.b)[hint_ty]) return error.UnsupportedConstruct;
                const start = tc.types.items(.a)[hint_ty];
                const expected = tc.extra_types.items[start..];
                for (params, 0..) |param, i|
                    inferCallType(tc, gparams, &type_args, param.ty, expected[i + 1], false);
                inferCallType(tc, gparams, &type_args, sig.ret_ty, expected[0], false);
            }
            for (type_args[0..nt]) |arg| {
                if (arg == typeck.TY_ERROR or tc.types.items(.tag)[arg] == .generic_param or
                    tc.types.items(.tag)[arg] == .type_var) return error.UnsupportedConstruct;
            }
        }
        const id = try ensureMonoFnWithConsts(self.gpa, self.ws, self.res, self.tctx, self.out, item, owner_ty, type_args, const_args);
        const spec = self.out.fn_specs.items[id];
        const params = spec.params[0..spec.param_len];
        var small: [64]TypeId = undefined;
        const inputs = if (params.len <= small.len) small[0..params.len] else try self.gpa.alloc(TypeId, params.len);
        defer if (params.len > small.len) self.gpa.free(inputs);
        for (params, inputs) |param, *input| input.* = param.ty;
        const ty = try self.tctx.internFnPtr(self.gpa, spec.ret_ty, inputs);
        return .{ .kind = .scalar, .ty = ty, .val = try self.b.fnPtr(id) };
    }
    const starts = self.lexed().tokens.items(.start);
    const full = if (segs.len > 1 and end_tok <= starts.len) self.src()[starts[start_tok] .. starts[end_tok - 1] + self.tokSlice(end_tok - 1).len] else last_str;
    self.noteError(if (segs.len > 1) "UnresolvedPath" else "UnknownVariable", full, path_node, "unresolved path");
    if (!self.opts.json_errors and self.opts.collect_errors <= 1) std.debug.print("  -> unresolved path ending in {s} at token {d}\n", .{ last_str, start_tok });
    return error.UnknownVariable;
}
