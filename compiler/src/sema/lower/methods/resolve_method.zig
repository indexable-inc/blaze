const root = @import("../../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const SymId = root.SymId;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const NONE = root.NONE;
const Val = root.Val;
const fixedAliasSelf = root.fixedAliasSelf;
const FnLowerer = root.FnLowerer;
const Bounds = FnLowerer.Bounds;
const PathSegs = FnLowerer.PathSegs;
const primitiveFromName = root.primitiveFromName;

pub fn importedOwner(self: *FnLowerer, segs: PathSegs) ?resolve.ResolveResult.BuiltinAlias {
    if (segs.len != 2) return null;
    const tok = segs.toks[0];
    // Multiple call handlers probe the same path. Only file tokens and
    // module bindings are immutable across changes to the block environment.
    const subst = self.localSubst();
    const stable = self.macro_ast == null and subst.aliases == null;
    if (stable) {
        if (self.imported_owner) |last| {
            if (last.file == self.file_id and last.scope == self.scope and last.tok == tok) return last.alias;
        }
    }
    const sym = self.ws.interner.lookup(self.tokSlice(tok)) orelse return null;
    if (subst.lookupBlockUse(sym) != null) return null;
    const alias = subst.lookupBlockBuiltin(sym) orelse self.res.lookupBuiltinAlias(self.scope, sym);
    if (stable) self.imported_owner = .{ .file = self.file_id, .scope = self.scope, .tok = tok, .alias = alias };
    return alias;
}

pub const PathMember = enum { is_separator, MAIN_SEPARATOR, MAIN_SEPARATOR_STR, absolute };

pub fn stdPathMember(self: *FnLowerer, segs: PathSegs) ?PathMember {
    const name = switch (segs.len) {
        1 => blk: {
            const binding = self.ws.interner.lookup(self.tokSlice(segs.toks[0])) orelse return null;
            if (self.lookupLocal(binding) != null or self.lookupBlockUse(binding) != null) return null;
            const alias = self.localSubst().lookupBlockBuiltin(binding) orelse self.res.lookupBuiltinAlias(self.scope, binding) orelse return null;
            if (!std.mem.eql(u8, self.ws.interner.get(alias.namespace), "path")) return null;
            break :blk self.ws.interner.get(alias.name);
        },
        2 => blk: {
            const alias = self.importedOwner(segs) orelse return null;
            if (!std.mem.eql(u8, self.ws.interner.get(alias.namespace), "std") or
                !std.mem.eql(u8, self.ws.interner.get(alias.name), "path")) return null;
            break :blk self.tokSlice(segs.toks[1]);
        },
        3 => if (std.mem.eql(u8, self.tokSlice(segs.toks[0]), "std") and
            std.mem.eql(u8, self.tokSlice(segs.toks[1]), "path")) self.tokSlice(segs.toks[2]) else return null,
        else => return null,
    };
    return std.meta.stringToEnum(PathMember, name);
}

pub fn pathSeparator(self: *FnLowerer, arg: Val) !Val {
    if (arg.ty != typeck.TY_CHAR) return error.UnsupportedConstruct;
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try runtime_helpers.isPathSeparator(&self.b, try self.toScalar(arg)) };
}

pub fn explicitStdOwner(self: *FnLowerer, segs: PathSegs) bool {
    if (segs.len < 2) return false;
    const root_node = self.tokSlice(segs.toks[0]);
    if (segs.len == 2) return self.importedOwner(segs) != null;
    return std.mem.eql(u8, root_node, "std") or
        (segs.len == 3 and (std.mem.eql(u8, root_node, "fs") or std.mem.eql(u8, root_node, "io")));
}

pub fn scopedOwner(self: *FnLowerer, segs: PathSegs) !?ItemId {
    if (segs.len < 2 or self.explicitStdOwner(segs)) return null;
    const owner = self.ws.interner.lookup(self.tokSlice(segs.toks[segs.len - 2])) orelse return null;
    if (segs.len == 2) return self.lookupBlockUse(owner) orelse self.res.scopedType(self.scope, owner);
    const scope = try self.moduleScope(segs.toks[0 .. segs.len - 2]) orelse return null;
    return self.res.scopedType(scope, owner);
}

// Block aliases have AST nodes but no resolver ItemId. Inspect only the
// enclosing function's blocks, including declarations after the use.
pub fn localAlias(self: *FnLowerer, start: u32, close: u32, owner: SymId) Allocator.Error!?TypeId {
    if (self.item_id == NONE or self.res.items.items(.file_id)[self.item_id] != self.file_id) return null;
    switch (self.res.items.items(.kind)[self.item_id]) {
        .fn_def, .method_def => {},
        else => return null,
    }
    const tree = &self.ws.files.items(.ast)[self.file_id];
    const body = tree.fnInfo(self.res.items.items(.ast_node)[self.item_id]).body;
    const nodes = tree.nodes;
    const main = nodes.items(.main_tok);
    if (body == parser.null_node or main[body] >= start) return null;
    const tags = self.lexed().tokens.items(.tag);
    var block = body;
    var best: ?NodeIndex = null;
    var opening = main[body];
    while (main[block] >= main[body]) {
        if (nodes.items(.tag)[block] == .expr_block and main[block] >= opening and main[block] < start) {
            for (tree.extra_data.items[nodes.items(.lhs)[block]..nodes.items(.rhs)[block]]) |stmt| {
                if (nodes.items(.tag)[stmt] != .stmt_item) continue;
                const decl = nodes.items(.lhs)[stmt];
                if (decl == parser.null_node or nodes.items(.tag)[decl] != .item_type_alias or tree.cfg_disabled_nodes.contains(decl)) continue;
                if (!std.mem.eql(u8, self.tokSlice(nodes.items(.lhs)[decl]), self.ws.interner.get(owner))) continue;
                // Exclude completed sibling blocks.
                var depth: usize = 0;
                for (tags[main[block]..start]) |tag| {
                    if (tag == .l_brace) depth += 1;
                    if (tag == .r_brace) {
                        depth -|= 1;
                        if (depth == 0) break;
                    }
                }
                if (depth != 0) {
                    best = decl;
                    opening = main[block];
                }
            }
        }
        if (block == 0) break;
        block -= 1;
    }
    const decl = best orelse return null;
    const target = nodes.items(.rhs)[decl];
    if (target == parser.null_node) return typeck.TY_ERROR;
    var subst = self.localSubst();
    // An item cannot capture the enclosing function's generic parameters.
    subst.len = 0;
    subst.const_len = 0;
    const params = try typeck.extractItemGenericParams(self.gpa, self.ws, self.file_id, decl);
    var cursor = start + 1;
    if (tags[cursor] == .colon_colon) cursor += 1;
    cursor += 1;
    for (params.syms[0..params.len], 0..) |sym, i| {
        if (params.is_const[i]) return typeck.TY_ERROR;
        const arg = typeck.nextGenericArg(tags, &cursor, close);
        const ty = if (arg) |span| try self.resolveTypeSpan(span[0], span[1]) else try self.tctx.internGenericParam(self.gpa, sym);
        subst.add(sym, ty);
    }
    return try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, self.file_id, target, &subst);
}

pub fn associatedOwner(self: *FnLowerer, segs: PathSegs, owner: SymId) !TypeId {
    if (segs.len == 2 and std.mem.eql(u8, self.tokSlice(segs.toks[0]), "Self")) return self.self_ty;
    if (segs.len == 2 and segs.start == segs.toks[0]) {
        if (try localAlias(self, segs.start, segs.toks[1] - 2, owner)) |ty| return ty;
    }
    const owner_name = if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.ws.interner.get(owner);
    if (try @import("../call/simd.zig").vectorType(self, owner_name)) |ty| return ty;
    if (try self.tctx.neonType(self.gpa, self.ws, owner_name)) |ty| return ty;
    if (segs.len > 2 or segs.start != segs.toks[0] or segs.toks[1] > segs.toks[0] + 2 or self.explicitStdOwner(segs)) {
        const ty = try self.resolveTypeSpan(segs.start, segs.toks[segs.len - 1] - 1);
        if (self.explicitStdOwner(segs) and !self.tctx.isIoError(ty)) return typeck.TY_ERROR;
        return ty;
    }
    if (self.subst.lookup(owner)) |ty| return ty;
    if (primitiveFromName(self.tokSlice(segs.toks[0]))) |ty| return ty;
    const item = try self.scopedOwner(segs) orelse
        (if (segs.len == 2) self.res.lookupType(owner) else null) orelse return typeck.TY_ERROR;
    return self.tctx.item_to_type.get(item) orelse typeck.TY_ERROR;
}

pub fn receiverItem(tc: *const typeck.TypeContext, receiver_ty: TypeId) ItemId {
    const ty = tc.derefAll(receiver_ty);
    if (ty >= tc.types.len) return NONE;
    const index = tc.types.items(.a)[ty];
    return switch (tc.types.items(.tag)[ty]) {
        .struct_ty => tc.structs.items(.item_id)[index],
        .enum_ty => tc.enums.items(.item_id)[index],
        else => NONE,
    };
}

pub fn instantiatedOwner(self: *FnLowerer, item: ItemId, ty: TypeId) ?TypeId {
    const candidate = self.tctx.derefAll(ty);
    if (receiverItem(self.tctx, candidate) != item or self.tctx.item_to_type.get(item) == candidate) return null;
    const bindings = self.tctx.nominalSubst(candidate) orelse return null;
    for (bindings.args[0..bindings.len]) |arg| {
        if (arg == typeck.TY_ERROR or arg >= self.tctx.types.len) return null;
        switch (self.tctx.types.items(.tag)[arg]) {
            .generic_param, .type_var => return null,
            else => {},
        }
    }
    return candidate;
}

pub fn concreteOwner(self: *FnLowerer, ty: TypeId, fallback: SymId) SymId {
    if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .string_ty) return self.ws.interner.lookup("String") orelse fallback;
    if (self.tctx.structNameSym(ty)) |symbol| return symbol;
    const builtin = self.tctx.builtinOwner(ty) orelse return fallback;
    return self.ws.interner.lookup(builtin) orelse fallback;
}

// The index includes where-bound self parameters in its unconstrained
// constructor bucket, but only inline bounds populate blanket_defaults.
// Accept a single parameter and require every predicate to hold.
fn whereDefault(self: *FnLowerer, row: resolve.TraitImplRow, ty: TypeId, owner: SymId, name: SymId, local_iterator: bool) ?ItemId {
    const method = defaultBody(self, row.trait_name, name) orelse return null;
    const tree = &self.ws.files.items(.ast)[row.file_id];
    const info = tree.implInfo(row.impl_node);
    if (info.is_negative or info.members.len != 0) return null;
    const lex = &self.ws.files.items(.lexed)[row.file_id];
    const src = self.ws.files.items(.src)[row.file_id];
    const tags = lex.tokens.items(.tag);
    const first = tree.nodes.items(.main_tok)[row.impl_node] + 1;
    var i = tree.nodes.items(.rhs)[info.self_ty];
    if (first + 2 >= tags.len or tags[first] != .lt or tags[first + 1] != .ident or tags[first + 2] != .gt) return null;
    if (i + 4 >= tags.len or tags[i] != .kw_where or tags[i + 2] != .colon) return null;
    const param = self.ws.interner.get(row.self_type);
    if (!std.mem.eql(u8, resolve.tokText(src, lex, first + 1), param) or !std.mem.eql(u8, resolve.tokText(src, lex, i + 1), param)) return null;
    i += 3;
    while (i + 1 < tags.len and tags[i] == .ident) {
        const text = resolve.tokText(src, lex, i);
        if (std.mem.eql(u8, text, "Sized")) {
            if (ty == typeck.TY_STR or self.tctx.types.items(.tag)[ty] == .slice) return null;
        } else {
            const bound = self.ws.interner.lookup(text) orelse return null;
            if (!self.matchesBlanketBound(ty, owner, bound, local_iterator)) return null;
        }
        i += 1;
        if (tags[i] == .l_brace or (tags[i] == .comma and i + 1 < tags.len and tags[i + 1] == .l_brace)) return method;
        if (tags[i] != .plus) return null;
        i += 1;
    }
    return null;
}

// Bounded impl members are deliberately absent from lookupBlanket. A
// declaration without a body is not callable, and an override wins over
// the trait default even when the latter is present in blanket_defaults.
fn boundedOverride(self: *FnLowerer, ty: TypeId, name: SymId, required: ?SymId, local_iterator: bool) ?ItemId {
    const res = self.res;
    const owner = self.concreteOwner(ty, .empty);
    var selected: ?ItemId = null;
    for (res.trait_index.blankets.items, res.trait_index.masks.items) |index, mask| {
        if (mask != @import("../../trait_index.zig").signature(res.trait_impls.items[index].trait_name, .any, .empty)) continue;
        const row = res.trait_impls.items[index];
        if (required) |trait| if (row.trait_name != trait) continue;
        const bound = row.blanket_bound orelse {
            const method = whereDefault(self, row, ty, owner, name, local_iterator) orelse continue;
            if (selected != null and selected.? != method) return null;
            selected = method;
            continue;
        };
        if (bound == .empty or row.is_ref_blanket) continue;
        if (!res.trait_methods.contains(.{ .owner_type = row.trait_name, .method_name = name })) continue;
        const tree = &self.ws.files.items(.ast)[row.file_id];
        for (tree.implInfo(row.impl_node).members) |member| {
            if (tree.nodes.items(.tag)[member] != .item_fn) continue;
            const item = res.item_by_node.get(.{ .file = row.file_id, .node = member }) orelse continue;
            if (res.items.items(.name)[item] != name) continue;
            if (!self.matchesBlanketBound(ty, owner, bound, local_iterator)) continue;
            if (selected != null and selected.? != item) return null;
            selected = item;
        }
    }
    return selected;
}

pub fn blanketMethod(self: *FnLowerer, ty: TypeId, name: SymId, trait: ?SymId) ?ItemId {
    if (ty == typeck.TY_ERROR) return null;
    const item = self.res.lookupBlanket(name, trait) orelse return boundedOverride(self, ty, name, trait, false);

    return if (self.res.items.items(.kind)[item] == .method_def) item else null;
}

// Preserve declaration precedence unless a concrete alias matches exactly.
pub fn selectMethod(self: *FnLowerer, ty: TypeId, head: ItemId, trait: ?SymId, call: ?PathCall) ?ItemId {
    const actual = self.tctx.derefAll(ty);
    var fallback: ?ItemId = null;
    var next: ?ItemId = head;
    while (next) |method| : (next = self.res.next_method.get(method)) {
        if (trait) |required| {
            if (self.res.items.items(.trait_name)[method] != required) continue;
        }
        if (call) |args| if (!self.matchesPathCall(method, ty, args)) continue;
        if (fixedAliasSelf(self.tctx, method)) |target| {
            if (target == actual) return method;
            const nominal = receiverItem(self.tctx, target);
            if (actual != typeck.TY_ERROR and self.tctx.item_to_type.get(nominal) != actual) continue;
        }
        if (self.tctx.nominalSubst(actual)) |subst| {
            if (subst.const_len != 0) {
                if (self.tctx.fn_sigs.get(method)) |sig| {
                    if (sig.owner_type_id == actual) return method;
                }
            }
        }
        if (fallback == null) fallback = method;
    }
    return fallback;
}

pub fn lookupReceiverMethod(self: *FnLowerer, ty: TypeId, owner: SymId, name: SymId) ?ItemId {
    const item = receiverItem(self.tctx, ty);
    const symbol = self.concreteOwner(ty, owner);
    const direct = if (item != NONE) blk: {
        if (self.res.inherent_methods.get(.{ .owner = item, .name = name })) |head| {
            if (self.selectMethod(ty, head, null, null)) |method| break :blk method;
        }
        if (self.res.item_trait_methods.get(.{ .owner = item, .name = name })) |head|
            break :blk self.selectMethod(ty, head, null, null);
        // An unresolved impl path is indexed by symbol. Only recover it if
        // type checking independently resolved the same nominal receiver.
        if (self.res.lookupMethod(symbol, name)) |method| {
            if (self.tctx.fn_sigs.get(method)) |sig| {
                if (receiverItem(self.tctx, sig.owner_type_id) == item and
                    self.res.items.items(.trait_name)[method] == .empty)
                    break :blk self.selectMethod(ty, method, null, null);
            }
        }
        break :blk self.res.lookupItemDefault(item, name);
    } else self.res.lookupMethodOrTraitDefault(symbol, name);
    return direct orelse inheritedReceiverMethod(self, ty, item, symbol, name) orelse self.lookupBlanketDefault(ty, symbol, name, false) orelse self.blanketMethod(ty, name, null);
}

fn inheritedReceiverMethod(self: *FnLowerer, ty: TypeId, item: ItemId, symbol: SymId, name: SymId) ?ItemId {
    var next = if (item != NONE) self.res.first_impl.get(self.res.nominalOwner(item)) else self.res.first_builtin_impl.get(symbol);
    while (next) |index| {
        const row = self.res.trait_impls.items[index];
        next = row.next_for_owner;
        const trait = row.trait_item orelse continue;
        var fuel: usize = 64;
        const method = inheritedMethod(self, ty, symbol, trait, name, &fuel);
        if (fuel == 0) return null;
        if (method != null) return method;
    }
    return null;
}

pub fn lookupRefBlanketMethod(self: *FnLowerer, recv_ty: TypeId, name: SymId) ?ItemId {
    const tag = self.tctx.types.items(.tag)[recv_ty];
    if (tag != .ref_imm and tag != .ref_mut) return null;
    const inner = self.tctx.derefType(recv_ty);
    var kind: usize = @intFromBool(tag == .ref_mut);
    while (true) : (kind -= 1) {
        var next = self.res.first_ref_impl[kind];
        while (next) |index| {
            const imp = self.res.trait_impls.items[index];
            next = imp.next_for_owner;
            const tree = &self.ws.files.items(.ast)[imp.file_id];
            for (tree.implInfo(imp.impl_node).members) |member| {
                if (tree.nodes.items(.tag)[member] != .item_fn) continue;
                const item = self.res.item_by_node.get(.{ .file = imp.file_id, .node = member }) orelse continue;
                if (self.res.items.items(.name)[item] != name or !self.takesReceiver(item)) continue;
                const bound = imp.blanket_bound orelse .empty;
                if (bound == .empty or self.matchesBlanketBound(inner, self.tctx.structNameSym(inner) orelse .empty, bound, false)) return item;
            }
        }
        if (kind == 0) return null;
    }
}

pub fn isTcpStream(self: *FnLowerer, ty: TypeId) bool {
    return @import("../stdlib.zig").netOwner(self, ty) == .TcpStream;
}

pub fn poisonErrorType(self: *FnLowerer, payload: TypeId) !TypeId {
    const name = try self.ws.interner.intern(self.gpa, "$sync::PoisonError");
    for (self.tctx.types.items(.tag), 0..) |tag, i| {
        if (tag != .struct_ty or self.tctx.structNameSym(@intCast(i)) != name) continue;
        const field = self.tctx.lookupStructFieldByIndex(@intCast(i), 0) orelse continue;
        if (field.ty == payload) return @intCast(i);
    }
    return self.tctx.createAnonStruct(self.gpa, name, &.{.empty}, &.{payload});
}

pub fn matchesBlanketBound(self: *FnLowerer, ty: TypeId, owner: SymId, bound: SymId, local_iterator: bool) bool {
    const item = receiverItem(self.tctx, ty);
    if (item != NONE) {
        if (self.res.hasItemTraitImpl(item, bound)) return true;
    } else if (owner != .empty and self.res.hasTraitImpl(owner, bound)) return true;
    const trait_name = self.ws.interner.get(bound);
    const eql = std.mem.eql;
    if (eql(u8, trait_name, "RangeBounds")) {
        if (ty >= self.tctx.types.len) return false;
        if (self.tctx.types.items(.tag)[ty] == .range_ty) return true;
        if (self.tctx.types.items(.tag)[ty] != .tuple or self.tctx.types.items(.b)[ty] != 2) return false;
        const left = self.tctx.boundElem(self.tupleField(ty, 0).?.ty) orelse return false;
        const right = self.tctx.boundElem(self.tupleField(ty, 1).?.ty) orelse return false;
        return left == right or left == typeck.TY_ERROR or right == typeck.TY_ERROR;
    }
    if (eql(u8, trait_name, "AsRawHandle") or eql(u8, trait_name, "AsRawFd") or eql(u8, trait_name, "AsFd")) return self.isFd(ty);
    if (eql(u8, trait_name, "Write"))
        return self.fdWriter(ty) or isTcpStream(self, ty) or self.tctx.io_sink == ty or self.bufWriterInner(ty) != null or
            (self.tctx.types.items(.tag)[ty] == .vec_ty and self.bufferElem(ty) == typeck.TY_U8);
    if (eql(u8, trait_name, "Read") or eql(u8, trait_name, "BufRead")) {
        const repr = if (owner == .empty) "" else self.ws.interner.get(owner);
        if (eql(u8, repr, "$std::io::BufReader") or eql(u8, repr, "$std::io::Take") or
            ty == typeck.TY_SLICE_U8 or self.tctx.derefAll(typeck.TY_SLICE_U8) == ty) return true;
        return eql(u8, trait_name, "Read") and (self.readableFd(ty) or isTcpStream(self, ty) or self.tctx.io_repeat == ty);
    }
    if (!eql(u8, trait_name, "Iterator") and !eql(u8, trait_name, "ExactSizeIterator") and
        !eql(u8, trait_name, "DoubleEndedIterator") and !eql(u8, trait_name, "IntoIterator")) return false;
    return local_iterator or (ty < self.tctx.types.len and switch (self.tctx.types.items(.tag)[ty]) {
        .range_ty => self.tctx.rangeKind(ty).hasStart() and
            (self.tctx.rangeKind(ty).hasEnd() or eql(u8, trait_name, "Iterator") or eql(u8, trait_name, "IntoIterator")),
        .vec_ty => self.tctx.types.items(.b)[ty] == 1,
        else => self.storedIterator(ty) != null or self.iteratorNextMethod(ty) != null,
    });
}

pub fn lookupBlanketDefault(self: *FnLowerer, ty: TypeId, owner: SymId, name: SymId, local_iterator: bool) ?ItemId {
    const candidates = self.res.blanket_defaults.get(name) orelse return if (local_iterator) boundedOverride(self, ty, name, null, true) else null;
    var selected: ?ItemId = null;
    var scoped = false;
    var ambiguous = false;
    for (candidates.items) |candidate| {
        const bound = candidate.bound;
        if (bound != .empty and !self.matchesBlanketBound(ty, owner, bound, local_iterator)) continue;
        const trait = self.res.items.items(.trait_name)[candidate.method];
        const method = boundedOverride(self, ty, name, trait, local_iterator) orelse candidate.method;
        var visible = self.res.lookupInScope(self.scope, trait) != null;
        for (self.use_aliases.items) |alias| {
            if (alias.target != .item) continue;
            if (self.res.items.items(.name)[alias.target.item] == trait) visible = true;
        }
        if (scoped and !visible) continue;
        if (visible and !scoped) {
            selected = null;
            ambiguous = false;
            scoped = true;
        }
        if (selected != null and selected.? != method) ambiguous = true;
        selected = method;
    }
    return if (ambiguous) null else selected;
}

// A block import can distinguish same-named methods of several traits
// implemented by one nominal receiver. Inherent methods still win.
pub fn lookupDotMethod(self: *FnLowerer, ty: TypeId, owner: SymId, name: SymId) !?ItemId {
    var fallback = self.lookupReceiverMethod(ty, owner, name);
    if (fallback) |candidate| {
        if (!self.takesReceiver(candidate)) fallback = null;
    }
    if (fallback) |method| {
        if (self.res.items.items(.trait_name)[method] == .empty) return method;
    }
    const item = receiverItem(self.tctx, ty);
    if (item == NONE) return fallback;
    var selected: ?ItemId = null;
    for (self.use_aliases.items) |alias| {
        if (alias.target != .item) continue;
        const file = self.res.items.items(.file_id)[alias.target.item];
        const node = self.res.items.items(.ast_node)[alias.target.item];
        if (file >= self.ws.files.len) continue;
        const nodes = self.ws.files.items(.ast)[file].nodes;
        if (node >= nodes.len or nodes.items(.tag)[node] != .item_trait) continue;
        const trait = self.res.items.items(.name)[alias.target.item];
        const candidate = self.traitMethodOrDefault(ty, owner, trait, name) orelse continue;
        if (!self.takesReceiver(candidate)) continue;
        if (selected != null and selected.? != candidate) return error.UnsupportedConstruct;
        selected = candidate;
    }
    return selected orelse fallback;
}

const selection = @import("../traits/selection.zig");
pub fn lookupTraitMethod(self: *FnLowerer, ty: TypeId, owner: SymId, trait_sym: SymId, name: SymId) ?ItemId {
    const item = receiverItem(self.tctx, ty);
    if (item != NONE) {
        const head = if (self.res.indexed_impls == self.res.trait_impls.items.len)
            selection.indexed(self.res, .nominal, trait_sym, self.res.nominalOwner(item), name) orelse return null
        else
            self.res.item_trait_methods.get(.{ .owner = item, .name = name }) orelse return null;
        return self.selectMethod(ty, head, trait_sym, null);
    }
    return selection.indexed(self.res, .builtin, trait_sym, owner.index(), name);
}

fn inheritedMethod(self: *FnLowerer, ty: TypeId, owner: SymId, trait: ItemId, name: SymId, fuel: *usize) ?ItemId {
    if (fuel.* == 0) return null;
    fuel.* -= 1;
    const parents = self.res.trait_supertraits.get(trait) orelse return null;
    var found: ?ItemId = null;
    for (parents.items) |parent| {
        const symbol = self.res.items.items(.name)[parent];
        const method = self.lookupTraitMethod(ty, owner, symbol, name) orelse
            defaultBody(self, symbol, name) orelse inheritedMethod(self, ty, owner, parent, name, fuel) orelse continue;
        if (found != null and found.? != method) return null;
        found = method;
    }
    return found;
}

fn defaultBody(self: *FnLowerer, trait: SymId, name: SymId) ?ItemId {
    const method = self.res.trait_methods.get(.{ .owner_type = trait, .method_name = name }) orelse return null;
    const target_ast = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[method]];
    return if (target_ast.fnInfo(self.res.items.items(.ast_node)[method]).body != parser.null_node) method else null;
}

pub fn traitMethodOrDefault(self: *FnLowerer, ty: TypeId, owner: SymId, trait: SymId, name: SymId) ?ItemId {
    if (self.lookupTraitMethod(ty, owner, trait, name)) |method| return method;
    const item = receiverItem(self.tctx, ty);
    const implemented = if (item != NONE) self.res.hasItemTraitImpl(item, trait) else self.res.hasTraitImpl(owner, trait);
    if (!implemented) return self.blanketMethod(ty, name, trait);
    if (defaultBody(self, trait, name)) |method| return method;
    const declaration = self.res.scopedType(self.scope, trait) orelse self.res.lookupType(trait) orelse return null;
    var fuel: usize = 64;
    const method = inheritedMethod(self, ty, owner, declaration, name, &fuel);
    return if (fuel == 0) null else method;
}

pub fn takesReceiver(self: *FnLowerer, method: ItemId) bool {
    const target_ast = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[method]];
    const params = target_ast.fnInfo(self.res.items.items(.ast_node)[method]).params;
    return params.len != 0 and target_ast.nodes.items(.lhs)[params[0]] == parser.null_node;
}

pub const PathMethod = struct { item: ItemId, ty: TypeId };

pub fn builtinImplMethod(self: *FnLowerer, symbol: SymId, name: SymId, ty: TypeId) (Allocator.Error || error{AmbiguousMethod})!?PathMethod {
    var selected: ?PathMethod = null;
    var visible = false;
    var ambiguous = false;
    var cursor = self.res.first_builtin_impl.get(symbol);
    while (cursor) |index| {
        const row = self.res.trait_impls.items[index];
        cursor = row.next_for_owner;
        const ast_file = &self.ws.files.items(.ast)[row.file_id];
        const info = ast_file.implInfo(row.impl_node);
        // Unqualified calls still need every visible trait for ambiguity.
        const method = builtinOverride(self.res, row, symbol, name) orelse blk: {
            const item = self.res.trait_methods.get(.{ .owner_type = row.trait_name, .method_name = name }) orelse continue;
            const decl = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[item]];
            if (decl.fnInfo(self.res.items.items(.ast_node)[item]).body == parser.null_node) continue;
            break :blk item;
        };
        const target = try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, row.file_id, info.self_ty, &.{ .scope = row.scope });
        if (target == typeck.TY_ERROR or (ty != typeck.TY_ERROR and target != ty)) continue;
        const scoped = self.ws.files.items(.crate_id)[row.file_id] == self.ws.files.items(.crate_id)[self.file_id] and self.res.lookupInScope(self.scope, row.trait_name) != null;
        if (visible and !scoped) continue;
        ambiguous = selected != null and visible == scoped;
        visible = scoped;
        selected = .{ .item = method, .ty = target };
    }
    if (ambiguous) return error.AmbiguousMethod;
    return selected;
}

pub const PathCall = struct {
    len: usize,
    first_node: ?NodeIndex = null,
    first: ?TypeId = null,
};

pub fn matchesPathCall(self: *FnLowerer, method: ItemId, ty: TypeId, call: PathCall) bool {
    const tree = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[method]];
    const params = tree.fnInfo(self.res.items.items(.ast_node)[method]).params;
    if (params.len != call.len) return false;
    const first = call.first orelse return true;
    if (!self.takesReceiver(method) or first == typeck.TY_ERROR) return true;
    return self.tctx.derefAll(first) == self.tctx.derefAll(ty) or
        (receiverItem(self.tctx, ty) != NONE and receiverItem(self.tctx, first) == receiverItem(self.tctx, ty));
}

pub fn boundPathMethod(self: *FnLowerer, generic: SymId, ty: TypeId, symbol: SymId, name: SymId) ?ItemId {
    if (self.item_id == NONE or self.macro_ast != null or self.res.items.items(.file_id)[self.item_id] != self.file_id) return null;
    switch (self.res.items.items(.kind)[self.item_id]) {
        .fn_def, .method_def => {},
        else => return null,
    }
    const tree = self.ast();
    const main = tree.nodes.items(.main_tok);
    const function = self.res.items.items(.ast_node)[self.item_id];
    const info = tree.fnInfo(function);
    if (info.body == parser.null_node) return null;
    const implementation = self.res.items.items(.impl_node)[self.item_id];
    for ([_]NodeIndex{ function, implementation }) |scope_node| {
        if (scope_node == parser.null_node) continue;
        const start = if (scope_node == function) info.name_tok + 1 else main[implementation] + 1;
        const end = if (scope_node == function) main[info.body] else main[function];
        var bounds = Bounds{ .start = start, .end = end, .i = start };
        while (bounds.next(self, self.ws.interner.get(generic))) |bound| {
            var path = bound;
            while (path + 2 < end and std.mem.eql(u8, self.tokSlice(path + 1), "::")) path += 2;
            const trait = self.ws.interner.lookup(self.tokSlice(path)) orelse continue;
            if (self.traitMethodOrDefault(ty, symbol, trait, name)) |method| return method;
            if (self.tctx.types.items(.tag)[ty] == .generic_param) {
                if (defaultBody(self, trait, name)) |method| return method;
                const declaration = self.res.scopedType(self.scope, trait) orelse self.res.lookupType(trait) orelse continue;
                var fuel: usize = 64;
                if (inheritedMethod(self, ty, symbol, declaration, name, &fuel)) |method| {
                    if (fuel != 0) return method;
                }
            }
        }
    }
    return null;
}

pub fn pathMethod(self: *FnLowerer, segs: PathSegs, ty: TypeId, owner: SymId, name: SymId, call: ?PathCall) Allocator.Error!?PathMethod {
    // Builtins have no nominal item. Keep the impl header alongside the
    // method, since a default's declaring trait cannot supply Self.
    const symbol = self.concreteOwner(ty, if (self.importedOwner(segs)) |alias| alias.name else owner);
    const simple = segs.len == 2 and segs.start == segs.toks[0];
    const is_self = simple and std.mem.eql(u8, self.tokSlice(segs.toks[0]), "Self");
    // A default body has an implicit Self: DeclaringTrait bound, even
    // when Self is supplied by self_ty rather than the substitution list.
    const declaring = if (is_self and self.item_id != NONE and
        self.res.items.items(.impl_node)[self.item_id] == parser.null_node)
        self.res.items.items(.trait_name)[self.item_id]
    else
        .empty;
    if (declaring != .empty) {
        if (self.traitMethodOrDefault(ty, symbol, declaring, name)) |method|
            return .{ .item = method, .ty = ty };
    }
    const generic = declaring != .empty or (simple and !is_self and self.subst.lookup(owner) != null);
    // A trait method used as a callable takes Self from its first
    // argument. Resolve only an impl of the trait named by the path.
    if (!generic and call != null and call.?.first != null) trait_path: {
        const trait = if (try self.scopedOwner(segs)) |decl| blk: {
            if (self.res.items.items(.kind)[decl] != .trait_def) break :trait_path;
            break :blk self.res.items.items(.name)[decl];
        } else if (simple) owner else break :trait_path;
        const receiver = self.tctx.derefAll(call.?.first.?);
        const concrete = self.concreteOwner(receiver, .empty);
        const item = self.lookupTraitMethod(receiver, concrete, trait, name) orelse break :trait_path;
        if (self.takesReceiver(item) and self.matchesPathCall(item, receiver, call.?)) return .{ .item = item, .ty = receiver };
    }
    const nominal = receiverItem(self.tctx, ty);
    if (generic) {
        if (self.boundPathMethod(owner, ty, symbol, name)) |method| return .{ .item = method, .ty = ty };
    }
    if (nominal != NONE and (generic or call != null)) {
        const traits = self.res.item_trait_methods.get(.{ .owner = nominal, .name = name });
        const inherent = if (generic) null else self.res.inherent_methods.get(.{ .owner = nominal, .name = name });
        if (traits != null and (generic or inherent != null)) {
            // Probe only collisions. Lowering the argument here would run its effects twice.
            var shape = call;
            if (shape) |*args| {
                if (args.first_node) |node| {
                    const tree = self.ast();
                    const borrowed = tree.nodes.items(.tag)[node] == .expr_unary and
                        self.lexed().tokens.items(.tag)[tree.nodes.items(.main_tok)[node]] == .amp;
                    const first = if (borrowed) tree.nodes.items(.lhs)[node] else node;
                    args.first = try self.hintReceiverType(first, &.{}, first);
                }
            }
            for ([_]?ItemId{ inherent, traits }) |candidate| {
                const head = candidate orelse continue;
                if (self.selectMethod(ty, head, null, shape)) |method|
                    return .{ .item = method, .ty = fixedAliasSelf(self.tctx, method) orelse ty };
            }
            return null;
        }
    }
    if (generic) {
        const direct = if (nominal != NONE) self.res.lookupItemDefault(nominal, name) else self.res.lookupMethodOrTraitDefault(symbol, name);
        const method = direct orelse inheritedReceiverMethod(self, ty, nominal, symbol, name) orelse self.lookupBlanketDefault(ty, symbol, name, false) orelse self.blanketMethod(ty, name, null) orelse return null;
        if (self.res.items.items(.trait_name)[method] == .empty) return null;
        return .{ .item = method, .ty = ty };
    }
    if (nominal == NONE and self.res.first_builtin_impl.contains(symbol) and
        (ty != typeck.TY_ERROR or ((segs.len == 2 or self.explicitStdOwner(segs)) and try self.scopedOwner(segs) == null)))
    {
        if (self.res.lookupMethod(symbol, name)) |item| {
            if (self.res.items.items(.trait_name)[item] == .empty) return .{ .item = item, .ty = ty };
        }
        const explicit = segs.toks[segs.len - 1] > segs.toks[segs.len - 2] + 2;
        if (explicit and ty == typeck.TY_ERROR) return null;
        const selected = self.builtinImplMethod(symbol, name, ty) catch |err| switch (err) {
            error.AmbiguousMethod => return null,
            error.OutOfMemory => return error.OutOfMemory,
        };
        if (selected != null) return selected;
        if (ty != typeck.TY_ERROR) {
            // A same-named impl for another instantiation is not a match.
            const item = self.lookupBlanketDefault(ty, symbol, name, false) orelse self.blanketMethod(ty, name, null) orelse return null;
            return .{ .item = item, .ty = ty };
        }
    }
    if (ty == typeck.TY_ERROR and (segs.len != 2 or segs.start != segs.toks[0] or self.explicitStdOwner(segs))) return null;
    const item = self.lookupReceiverMethod(ty, owner, name) orelse return null;
    return .{ .item = item, .ty = fixedAliasSelf(self.tctx, item) orelse ty };
}

pub fn associatedPathMethod(self: *FnLowerer, segs: PathSegs) Allocator.Error!?PathMethod {
    if (segs.len < 2) return null;
    const owner = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[segs.len - 2]));
    const name = try self.ws.interner.intern(self.gpa, self.tokSlice(segs.toks[segs.len - 1]));
    return self.pathMethod(segs, try self.associatedOwner(segs, owner), owner, name, null);
}

// A constructor may initialize a nested node without an explicit type.
// Only use the enclosing layout when all occurrences agree.
pub fn fieldOwner(self: *FnLowerer, item: ItemId) ?TypeId {
    if (self.self_ty >= self.tctx.types.len or self.tctx.types.items(.tag)[self.self_ty] != .struct_ty) return null;
    var candidate: ?TypeId = null;
    var index: u32 = 0;
    while (self.tctx.lookupStructFieldByIndex(self.self_ty, index)) |field| : (index += 1) {
        var nested = field.ty;
        if (self.tctx.types.items(.tag)[nested] == .cell_ty) nested = self.tctx.types.items(.a)[nested];
        while (self.tctx.nominalSubst(nested)) |bindings| {
            if (self.instantiatedOwner(item, nested)) |owner| {
                if (candidate != null and candidate.? != owner) return null;
                candidate = owner;
                break;
            }
            if (bindings.len != 1 or bindings.args[0] >= nested) break;
            nested = bindings.args[0];
        }
    }
    return candidate;
}

fn builtinOverride(res: *const root.resolve.ResolveResult, row: root.resolve.TraitImplRow, symbol: SymId, name: SymId) ?ItemId {
    const id = selection.indexed(res, .builtin, row.trait_name, symbol.index(), name) orelse return null;
    if (res.items.items(.file_id)[id] == row.file_id and res.items.items(.impl_node)[id] == row.impl_node) return id;
    for (selection.overloads(res, .builtin, row.trait_name, symbol.index(), name)) |entry| {
        if (res.items.items(.file_id)[entry.item] == row.file_id and res.items.items(.impl_node)[entry.item] == row.impl_node) return entry.item;
    }
    return null;
}
