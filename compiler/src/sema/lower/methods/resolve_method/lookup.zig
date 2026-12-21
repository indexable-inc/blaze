const root = @import("../../../lower.zig");
const std = root.std;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const SymId = root.SymId;
const ItemId = root.ItemId;
const TypeId = root.TypeId;
const NONE = root.NONE;
const fixedAliasSelf = root.fixedAliasSelf;
const FnLowerer = root.FnLowerer;

const receiverItem = @import("mod.zig").receiverItem;
const PathCall = @import("mod.zig").PathCall;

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
        if (mask != @import("../../../trait_index.zig").signature(res.trait_impls.items[index].trait_name, .any, .empty)) continue;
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

// Library impls for built-in types share the user method index. Restrict
// the early dispatch to those impls so a same-spelled nominal type never
// acquires a method just because its name occurs in core.
pub fn libraryMethod(self: *FnLowerer, ty: TypeId, spelling: []const u8) ?ItemId {
    const file = self.ws.library_file orelse return null;
    const name = self.ws.interner.lookup(spelling) orelse return null;
    const builtin = self.tctx.builtinOwner(ty) orelse return null;
    const owner = self.ws.interner.lookup(builtin) orelse return null;
    const method = self.lookupReceiverMethod(ty, owner, name) orelse return null;
    if (self.res.items.items(.file_id)[method] != file or !self.takesReceiver(method)) return null;
    return method;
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
    return direct orelse fallbackMethod(self, ty, item, symbol, name);
}

pub fn fallbackMethod(self: *FnLowerer, ty: TypeId, item: ItemId, symbol: SymId, name: SymId) ?ItemId {
    return inheritedReceiverMethod(self, ty, item, symbol, name) orelse self.lookupBlanketDefault(ty, symbol, name, false) orelse self.blanketMethod(ty, name, null);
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
        return self.fdWriter(ty) or @import("mod.zig").isTcpStream(self, ty) or self.tctx.io_sink == ty or self.bufWriterInner(ty) != null or
            (self.tctx.types.items(.tag)[ty] == .vec_ty and self.bufferElem(ty) == typeck.TY_U8);
    if (eql(u8, trait_name, "Read") or eql(u8, trait_name, "BufRead")) {
        const repr = if (owner == .empty) "" else self.ws.interner.get(owner);
        if (eql(u8, repr, "$std::io::BufReader") or eql(u8, repr, "$std::io::Take") or
            ty == typeck.TY_SLICE_U8 or self.tctx.derefAll(typeck.TY_SLICE_U8) == ty) return true;
        return eql(u8, trait_name, "Read") and (self.readableFd(ty) or @import("mod.zig").isTcpStream(self, ty) or self.tctx.io_repeat == ty);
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

const selection = @import("../../traits/selection.zig");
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

pub fn inheritedMethod(self: *FnLowerer, ty: TypeId, owner: SymId, trait: ItemId, name: SymId, fuel: *usize) ?ItemId {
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

pub fn defaultBody(self: *FnLowerer, trait: SymId, name: SymId) ?ItemId {
    const method = self.res.trait_methods.get(.{ .owner_type = trait, .method_name = name }) orelse return null;
    const target_ast = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[method]];
    return if (target_ast.fnInfo(self.res.items.items(.ast_node)[method]).body != parser.null_node) method else null;
}

pub fn traitMethodOrDefault(self: *FnLowerer, ty: TypeId, owner: SymId, trait: SymId, name: SymId) ?ItemId {
    return self.lookupTraitMethod(ty, owner, trait, name) orelse traitDefault(self, ty, owner, trait, name);
}

pub fn traitDefault(self: *FnLowerer, ty: TypeId, owner: SymId, trait: SymId, name: SymId) ?ItemId {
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
