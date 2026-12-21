const lowerArgument = @import("call.zig").lowerArgument;
const root = @import("../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const lexer = root.lexer;
const parser = root.parser;
const ssa = root.ssa;
const resolve = root.resolve;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const SymId = root.SymId;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Op = root.Op;
const NONE = root.NONE;
const Helper = root.Helper;
const Val = root.Val;
const isPairKind = root.isPairKind;
const isPairType = root.isPairType;
const pairKind = root.pairKind;
const fixedAliasSelf = root.fixedAliasSelf;
const resolveFnSpec = root.resolveFnSpec;
const ensureClosureFn = root.ensureClosureFn;
const ensureVecPushFn = root.ensureVecPushFn;
const ensureVecExtendFn = root.ensureVecExtendFn;
const ensureBytesEqFn = root.ensureBytesEqFn;
const ensureValidateUtf8Fn = root.ensureValidateUtf8Fn;
const FnLowerer = root.FnLowerer;
const pair128 = FnLowerer.pair128;
const LvalueAddr = FnLowerer.LvalueAddr;
const standard_streams = FnLowerer.standard_streams;
const WriterOp = FnLowerer.WriterOp;
const ReaderAdapterOp = FnLowerer.ReaderAdapterOp;
const Bounds = FnLowerer.Bounds;
const PointerMath = FnLowerer.PointerMath;
const pointerOp = FnLowerer.pointerOp;
const PathSegs = FnLowerer.PathSegs;
const primitiveFromName = root.primitiveFromName;
const resolveLowerTypeInAst = root.resolveLowerTypeInAst;

pub fn importedOwner(self: *FnLowerer, segs: PathSegs) ?resolve.ResolveResult.BuiltinAlias {
    if (segs.len != 2) return null;
    const sym = self.ws.interner.lookup(self.tokSlice(segs.toks[0])) orelse return null;
    if (self.lookupBlockUse(sym) != null) return null;
    return self.localSubst().lookupBlockBuiltin(sym) orelse self.res.lookupBuiltinAlias(self.scope, sym);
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

pub fn associatedOwner(self: *FnLowerer, segs: PathSegs, owner: SymId) !TypeId {
    if (segs.len == 2 and std.mem.eql(u8, self.tokSlice(segs.toks[0]), "Self")) return self.self_ty;
    const owner_name = if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.ws.interner.get(owner);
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

pub fn blanketMethod(self: *FnLowerer, ty: TypeId, name: SymId, trait: ?SymId) ?ItemId {
    if (ty == typeck.TY_ERROR) return null;
    const item = self.res.lookupBlanket(name, trait) orelse return null;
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
        break :blk self.res.lookupItemDefault(item, name);
    } else self.res.lookupMethodOrTraitDefault(symbol, name);
    return direct orelse self.lookupBlanketDefault(ty, symbol, name, false) orelse self.blanketMethod(ty, name, null);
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

fn isTcpStream(self: *FnLowerer, ty: TypeId) bool {
    return @import("stdlib.zig").netOwner(self, ty) == .TcpStream;
}

fn poisonErrorType(self: *FnLowerer, payload: TypeId) !TypeId {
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
    if (eql(u8, trait_name, "AsRawFd") or eql(u8, trait_name, "AsFd")) return self.isFd(ty);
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
    const candidates = self.res.blanket_defaults.get(name) orelse return null;
    var selected: ?ItemId = null;
    var scoped = false;
    var ambiguous = false;
    for (candidates.items) |candidate| {
        const bound = candidate.bound;
        if (bound != .empty and !self.matchesBlanketBound(ty, owner, bound, local_iterator)) continue;
        const trait = self.res.items.items(.trait_name)[candidate.method];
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
        if (selected != null and selected.? != candidate.method) ambiguous = true;
        selected = candidate.method;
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

pub fn lookupTraitMethod(self: *FnLowerer, ty: TypeId, owner: SymId, trait_sym: SymId, name: SymId) ?ItemId {
    const item = receiverItem(self.tctx, ty);
    if (item != NONE) {
        const head = self.res.item_trait_methods.get(.{ .owner = item, .name = name }) orelse return null;
        return self.selectMethod(ty, head, trait_sym, null);
    }
    return self.res.impl_methods.get(.{ .owner = owner, .trait_name = trait_sym, .method = name });
}

pub fn traitMethodOrDefault(self: *FnLowerer, ty: TypeId, owner: SymId, trait: SymId, name: SymId) ?ItemId {
    if (self.lookupTraitMethod(ty, owner, trait, name)) |method| return method;
    const method = self.res.trait_methods.get(.{ .owner_type = trait, .method_name = name }) orelse return null;
    const item = receiverItem(self.tctx, ty);
    const implemented = if (item != NONE) self.res.hasItemTraitImpl(item, trait) else self.res.hasTraitImpl(owner, trait);
    if (!implemented) return self.blanketMethod(ty, name, trait);
    const target_ast = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[method]];
    return if (target_ast.fnInfo(self.res.items.items(.ast_node)[method]).body != parser.null_node) method else null;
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
        const method = for (info.members) |member| {
            const item = self.res.item_by_node.get(.{ .file = row.file_id, .node = member }) orelse continue;
            if (self.res.items.items(.name)[item] == name) break item;
        } else blk: {
            const item = self.res.trait_methods.get(.{ .owner_type = row.trait_name, .method_name = name }) orelse continue;
            const decl = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[item]];
            if (decl.fnInfo(self.res.items.items(.ast_node)[item]).body == parser.null_node) continue;
            break :blk item;
        };
        const target = try typeck.resolveTypeNodeWithSubst(self.gpa, self.ws, self.res, self.tctx, row.file_id, info.self_ty, &.{ .scope = row.scope });
        if (target == typeck.TY_ERROR or (ty != typeck.TY_ERROR and target != ty)) continue;
        const scoped = self.res.lookupInScope(self.scope, row.trait_name) != null;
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
        }
    }
    return null;
}

pub fn pathMethod(self: *FnLowerer, segs: PathSegs, ty: TypeId, owner: SymId, name: SymId, call: ?PathCall) Allocator.Error!?PathMethod {
    // Builtins have no nominal item. Keep the impl header alongside the
    // method, since a default's declaring trait cannot supply Self.
    const symbol = self.concreteOwner(ty, if (self.importedOwner(segs)) |alias| alias.name else owner);
    const generic = segs.len == 2 and segs.start == segs.toks[0] and self.subst.lookup(owner) != null and
        !std.mem.eql(u8, self.tokSlice(segs.toks[0]), "Self");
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
        const method = direct orelse self.lookupBlanketDefault(ty, symbol, name, false) orelse self.blanketMethod(ty, name, null) orelse return null;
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

pub fn spreadHighBit(self: *FnLowerer, value: ValueId, bits: u8) !ValueId {
    var v = value;
    var shift: u64 = 1;
    while (shift < bits) : (shift *= 2)
        v = try self.b.bitOr(v, try self.b.lsr(v, try self.b.constU64(shift)));
    return v;
}

pub fn integerLog(self: *FnLowerer, x: Val, method: typeck.IntegerLog, args: []const NodeIndex) anyerror!Val {
    const b = &self.b;
    const wide = self.tctx.isInt128(x.ty);
    const ty: TypeId = if (self.tctx.isSigned(x.ty)) typeck.TY_I128 else typeck.TY_U128;
    const value = try self.convertPrimitive(x, ty);
    const base = if (method.base) |fixed|
        try self.const128(ty, fixed)
    else
        try self.convertPrimitive(try self.lowerExprWithHint(args[0], x.ty), ty);
    const zero = try self.const128(ty, 0);
    const one = try self.const128(ty, 1);
    var valid = (try self.wideBinary(.gt, value, zero)).val;
    if (method.base == null)
        valid = try b.bitAnd(valid, (try self.wideBinary(.gt, base, one)).val);
    if (!method.checked) try self.emitBoundsCheck(valid);

    // After k divisions n = floor(x / base^k). Never divide on the None path.
    const lo = self.allocVarId();
    const hi = self.allocVarId();
    const count = self.allocVarId();
    try b.writeVar(lo, b.current_block, value.val);
    if (wide) try b.writeVar(hi, b.current_block, value.len);
    try b.writeVar(count, b.current_block, zero.val);
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const k = try b.readVar(count, head);
    const n = pair128(typeck.TY_U128, try b.readVar(lo, head), if (wide) try b.readVar(hi, head) else zero.val);
    const more = if (wide) (try self.wideBinary(.gt_eq, n, base)).val else try b.cmp(.cmp_ule, base.val, n.val);
    try b.branch(try b.bitAnd(valid, more), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    if (wide) {
        const q = try self.wideBinary(.slash, n, base);
        try b.writeVar(lo, b.current_block, q.val);
        try b.writeVar(hi, b.current_block, q.len);
    } else {
        try b.writeVar(lo, b.current_block, try b.udiv(n.val, base.val));
    }
    try b.writeVar(count, b.current_block, try b.add(k, one.val));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    if (method.checked) return self.scalarOption(typeck.TY_U32, k, valid);
    return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = k };
}

pub const IntEndian = enum { to_le, to_be, swap_bytes };

pub fn swapLimb(self: *FnLowerer, value: ValueId, bits: u8) !ValueId {
    const b = &self.b;
    var v = value;
    // Exchange adjacent bytes, then halfwords, then words.
    for ([_]u64{ 0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0xffffffff }, [_]u8{ 8, 16, 32 }) |mask, shift| {
        if (shift >= bits) break;
        const m = try b.constU64(mask);
        const n = try b.constU64(shift);
        v = try b.bitOr(try b.shl(try b.bitAnd(v, m), n), try b.bitAnd(try b.lsr(v, n), m));
    }
    return v;
}

const BitCount = enum { count_ones, count_zeros, leading_zeros, leading_ones, trailing_zeros, trailing_ones };

fn countLimb(self: *FnLowerer, raw: ValueId, bits: u8, op: BitCount) !ValueId {
    const b = &self.b;
    // Mask signed narrow values too, since their high bits may be sign extended.
    const mask = try b.constU64(@as(u64, std.math.maxInt(u64)) >> @intCast(64 - bits));
    const x = try b.bitAnd(raw, mask);
    const value = switch (op) {
        .leading_ones, .trailing_ones => try b.bitXor(x, mask),
        .leading_zeros, .trailing_zeros, .count_ones, .count_zeros => x,
    };
    // Invert the filled prefix below the highest bit, or isolate the run
    // below the lowest bit. Both masks cover the whole limb for zero.
    var v = switch (op) {
        .leading_zeros, .leading_ones => try b.bitXor(mask, try self.spreadHighBit(value, bits)),
        .trailing_zeros, .trailing_ones => try b.bitAnd(try b.bitXor(value, mask), try b.sub(value, try b.constU64(1))),
        .count_ones, .count_zeros => value,
    };
    // Portable SWAR popcount for native and SFI.
    v = try b.sub(v, try b.bitAnd(try b.lsr(v, try b.constU64(1)), try b.constU64(0x5555_5555_5555_5555)));
    const pairs = try b.constU64(0x3333_3333_3333_3333);
    v = try b.add(try b.bitAnd(v, pairs), try b.bitAnd(try b.lsr(v, try b.constU64(2)), pairs));
    v = try b.bitAnd(try b.add(v, try b.lsr(v, try b.constU64(4))), try b.constU64(0x0F0F_0F0F_0F0F_0F0F));
    v = try b.lsr(try b.mul(v, try b.constU64(0x0101_0101_0101_0101)), try b.constU64(56));
    return if (op == .count_zeros) try b.sub(try b.constU64(bits), v) else v;
}

pub fn integerMethod(self: *FnLowerer, x: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const b = &self.b;
    const eq = std.mem.eql;
    const bits: u8 = @intCast(@max(@as(u32, 1), self.tctx.layoutOf(x.ty).size) * 8);
    const signed = self.tctx.isSigned(x.ty);

    if (typeck.IntegerLog.parse(name, args.len)) |method| return try self.integerLog(x, method, args);
    if (args.len == 0 and eq(u8, name, "wrapping_neg")) {
        if (x.kind == .int128) return try self.negate128(x);
        const masked = try self.maskToWidth(try b.sub(try b.constU64(0), try self.toScalar(x)), x.ty);
        return .{ .kind = .scalar, .ty = x.ty, .val = if (signed) try self.signExtendFromType(masked, x.ty) else masked };
    }
    const diff = args.len == 1 and eq(u8, name, "abs_diff");
    if (diff or (signed and args.len == 0 and eq(u8, name, "unsigned_abs"))) {
        const target: TypeId = if (!signed) x.ty else switch (x.ty) {
            typeck.TY_I8 => typeck.TY_U8,
            typeck.TY_I16 => typeck.TY_U16,
            typeck.TY_I32 => typeck.TY_U32,
            typeck.TY_I64 => typeck.TY_U64,
            typeck.TY_I128 => typeck.TY_U128,
            typeck.TY_ISIZE => typeck.TY_USIZE,
            else => return null,
        };
        if (diff) {
            const y = try self.lowerExprWithHint(args[0], x.ty);
            const less = try self.emitGenericLt(x, y);
            if (x.kind == .int128) {
                const delta = try self.wideBinary(.minus, x, y);
                return try self.convertPrimitive(try self.select128(less, try self.negate128(delta), delta), target);
            }
            const delta = try b.select(.u64, less, try b.sub(y.val, x.val), try b.sub(x.val, y.val));
            return .{ .kind = .scalar, .ty = target, .val = try self.maskToWidth(delta, target) };
        }
        const v = try self.convertPrimitive(x, typeck.TY_U128);
        const negative = try b.cmp(.cmp_lt, v.len, try b.constU64(0));
        return try self.convertPrimitive(try self.select128(negative, try self.negate128(v), v), target);
    }
    if (args.len == 0) {
        if (!signed and eq(u8, name, "next_power_of_two")) {
            const zero = try b.constU64(0);
            if (x.kind == .int128) {
                const one = try self.const128(x.ty, 1);
                const is_zero = try b.cmp(.cmp_eq, try b.bitOr(x.val, x.len), zero);
                const v = try self.wideAddSub(try self.select128(is_zero, one, x), one, true, null);
                // A set bit in the upper limb fills the entire lower limb.
                const lo = try b.select(.u64, try b.cmp(.cmp_eq, v.len, zero), try self.spreadHighBit(v.val, 64), try b.constU64(std.math.maxInt(u64)));
                const filled = pair128(x.ty, lo, try self.spreadHighBit(v.len, 64));
                return try self.wideAddSub(filled, one, false, null);
            }
            const one = try b.constU64(1);
            const value = try self.maskToWidth(try self.toScalar(x), x.ty);
            const v = try b.select(.u64, try b.cmp(.cmp_eq, value, zero), zero, try b.sub(value, one));
            const rounded = try b.add(try self.spreadHighBit(v, bits), one);
            return .{ .kind = .scalar, .ty = x.ty, .val = try self.maskToWidth(rounded, x.ty) };
        }
        if (std.meta.stringToEnum(IntEndian, name)) |op| {
            if (op == .to_le or bits == 8) return x;
            if (x.kind == .int128) return pair128(x.ty, try self.swapLimb(x.len, 64), try self.swapLimb(x.val, 64));
            const raw = try self.swapLimb(try self.toScalar(x), bits);
            const masked = try self.maskToWidth(raw, x.ty);
            return Val{ .kind = .scalar, .ty = x.ty, .val = if (signed) try self.signExtendFromType(masked, x.ty) else masked };
        }
        const is_le = eq(u8, name, "to_le_bytes") or eq(u8, name, "to_ne_bytes");
        const is_be = eq(u8, name, "to_be_bytes");
        if (is_le or is_be) {
            const n_bytes = self.tctx.layoutOf(x.ty).size;
            const slot = try self.emitEntryAlloca(@max(n_bytes, 8), 8);
            if (x.kind == .int128) {
                var bi: u32 = 0;
                while (bi < 16) : (bi += 1) {
                    const logical = if (is_le) bi else 15 - bi;
                    const limb = if (logical < 8) x.val else x.len;
                    const shift_amt: u64 = @as(u64, logical & 7) * 8;
                    const shifted = if (shift_amt == 0) limb else try b.lsr(limb, try b.constU64(shift_amt));
                    try b.store8(slot, shifted, bi);
                }
            } else {
                const sv = try self.toScalar(x);
                var bi: u32 = 0;
                while (bi < n_bytes) : (bi += 1) {
                    const shift_amt: u64 = if (is_le) @as(u64, bi) * 8 else @as(u64, n_bytes - 1 - bi) * 8;
                    const shifted = if (shift_amt == 0) sv else try b.lsr(sv, try b.constU64(shift_amt));
                    try b.store8(slot, shifted, bi);
                }
            }
            const arr_ty = try self.tctx.internArray(self.gpa, typeck.TY_U8, n_bytes);
            return .{ .kind = .agg_ptr, .ty = arr_ty, .val = slot };
        }
        if (!signed and eq(u8, name, "is_power_of_two")) {
            const zero = try b.constU64(0);
            const one = try b.constU64(1);
            const lo = if (x.kind == .int128) x.val else try self.maskToWidth(try self.toScalar(x), x.ty);
            var any = lo;
            var rest = try b.bitAnd(lo, try b.sub(lo, one));
            if (x.kind == .int128) {
                const borrow = try b.subsB(lo, one);
                rest = try b.bitOr(rest, try b.bitAnd(x.len, try b.sub(x.len, borrow)));
                any = try b.bitOr(lo, x.len);
            }
            const power = try b.bitAnd(try b.cmp(.cmp_ne, any, zero), try b.cmp(.cmp_eq, rest, zero));
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = power };
        }
        if (std.meta.stringToEnum(BitCount, name)) |op| {
            const result = if (x.kind == .int128) blk: {
                const low = try countLimb(self, x.val, 64, op);
                const high = try countLimb(self, x.len, 64, op);
                const total = try b.add(low, high);
                const first = switch (op) {
                    .count_ones, .count_zeros => break :blk total,
                    .leading_zeros, .leading_ones => high,
                    .trailing_zeros, .trailing_ones => low,
                };
                break :blk try b.select(.u64, try b.cmp(.cmp_eq, first, try b.constU64(64)), total, first);
            } else try countLimb(self, try self.toScalar(x), bits, op);
            return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = result };
        }
        return null;
    }

    if (args.len != 1) return null;
    const arg = args[0];

    if (eq(u8, name, "checked_next_multiple_of"))
        return try checkedNextMultiple(self, x, try self.lowerExprWithHint(arg, x.ty));

    if (eq(u8, name, "min") or eq(u8, name, "max")) {
        return try self.selectExtremum(x, try self.lowerExprWithHint(arg, x.ty), eq(u8, name, "min"));
    }
    if (!signed and x.kind == .int128 and eq(u8, name, "div_ceil")) {
        const rhs = try self.widen(try self.lowerExprWithHint(arg, x.ty), x.ty);
        const zero = try b.constU64(0);
        try self.emitBoundsCheck(try b.cmp(.cmp_ne, try b.bitOr(rhs.val, rhs.len), zero));
        const q = try self.wideBinary(.slash, x, rhs);
        const r = try self.wideBinary(.percent, x, rhs);
        const has_rem = try b.cmp(.cmp_ne, try b.bitOr(r.val, r.len), zero);
        const bump = try self.wideAddSub(q, try self.const128(x.ty, 1), false, null);
        return try self.select128(has_rem, bump, q);
    }
    if (x.kind != .int128) {
        if (eq(u8, name, "div_ceil")) {
            const zero = try b.constU64(0);
            const one = try b.constU64(1);
            if (signed) {
                const av = try self.signExtendFromType(try self.toScalar(x), x.ty);
                const bv = try self.signExtendFromType(try self.toScalar(try self.lowerExprWithHint(arg, x.ty)), x.ty);
                try self.emitBoundsCheck(try b.cmp(.cmp_ne, bv, zero));
                const q = try b.sdiv(av, bv);
                const r = try b.sub(av, try b.mul(q, bv));
                const has_rem = try b.cmp(.cmp_ne, r, zero);
                const same_sign = try b.cmp(.cmp_le, zero, try b.bitXor(av, bv));
                const bump = try b.bitAnd(has_rem, same_sign);
                const res = try b.add(q, try b.select(.u64, bump, one, zero));
                return .{ .kind = .scalar, .ty = x.ty, .val = try self.signExtendFromType(res, x.ty) };
            }
            const av = try self.maskToWidth(try self.toScalar(x), x.ty);
            const bv = try self.maskToWidth(try self.toScalar(try self.lowerExprWithHint(arg, x.ty)), x.ty);
            try self.emitBoundsCheck(try b.cmp(.cmp_ne, bv, zero));
            const q = try b.udiv(av, bv);
            const r = try b.urem(av, bv);
            const has_rem = try b.cmp(.cmp_ne, r, zero);
            return .{ .kind = .scalar, .ty = x.ty, .val = try b.add(q, try b.select(.u64, has_rem, one, zero)) };
        }
        if (eq(u8, name, "rotate_left") or eq(u8, name, "rotate_right")) {
            const sv = try self.maskToWidth(try self.toScalar(x), x.ty);
            const n_raw = try self.toScalar(try self.lowerExprWithHint(arg, typeck.TY_U32));
            const w_mask = try b.constU64(@as(u64, bits) - 1);
            const sh = try b.bitAnd(n_raw, w_mask);
            const inv = try b.bitAnd(try b.sub(try b.constU64(bits), sh), w_mask);
            const rotated = if (eq(u8, name, "rotate_left"))
                try b.bitOr(try b.shl(sv, sh), try b.lsr(sv, inv))
            else
                try b.bitOr(try b.lsr(sv, sh), try b.shl(sv, inv));
            const masked = try self.maskToWidth(rotated, x.ty);
            return .{ .kind = .scalar, .ty = x.ty, .val = if (signed) try self.signExtendFromType(masked, x.ty) else masked };
        }
        if (eq(u8, name, "wrapping_shl") or eq(u8, name, "wrapping_shr")) {
            const sv = try self.toScalar(x);
            const n_raw = try self.toScalar(try self.lowerExprWithHint(arg, typeck.TY_U32));
            const sh = try b.bitAnd(n_raw, try b.constU64(@as(u64, bits) - 1));
            const raw_val = if (eq(u8, name, "wrapping_shl"))
                try self.maskToWidth(try b.shl(sv, sh), x.ty)
            else if (signed)
                try b.asr(sv, sh)
            else
                try b.lsr(try self.maskToWidth(sv, x.ty), sh);
            const val = if (signed and eq(u8, name, "wrapping_shl")) try self.signExtendFromType(raw_val, x.ty) else raw_val;
            return .{ .kind = .scalar, .ty = x.ty, .val = val };
        }
        if (eq(u8, name, "overflowing_shl") or eq(u8, name, "overflowing_shr")) {
            const sv = try self.toScalar(x);
            const n_raw = try self.toScalar(try self.lowerExprWithHint(arg, typeck.TY_U32));
            const sh = try b.bitAnd(n_raw, try b.constU64(@as(u64, bits) - 1));
            const overflow = try b.cmp(.cmp_ule, try b.constU64(bits), n_raw);
            const raw_val = if (eq(u8, name, "overflowing_shl"))
                try self.maskToWidth(try b.shl(sv, sh), x.ty)
            else if (signed)
                try b.asr(sv, sh)
            else
                try b.lsr(try self.maskToWidth(sv, x.ty), sh);
            const val = if (signed and eq(u8, name, "overflowing_shl")) try self.signExtendFromType(raw_val, x.ty) else raw_val;
            const tup_ty = try self.tctx.internTuple(self.gpa, &.{ x.ty, typeck.TY_BOOL });
            const slot = try self.emitEntryAlloca(16, 8);
            try b.store64(slot, val, 0);
            try b.store64(slot, overflow, 8);
            return .{ .kind = .agg_ptr, .ty = tup_ty, .val = slot };
        }
        if (eq(u8, name, "checked_shl") or eq(u8, name, "checked_shr")) {
            const sv = try self.toScalar(x);
            const n_v = try self.toScalar(try self.lowerExprWithHint(arg, typeck.TY_U32));
            const ok = try b.cmp(.cmp_ult, n_v, try b.constU64(bits));
            const raw_val = if (eq(u8, name, "checked_shl"))
                try self.maskToWidth(try b.shl(sv, n_v), x.ty)
            else if (signed)
                try b.asr(sv, n_v)
            else
                try b.lsr(try self.maskToWidth(sv, x.ty), n_v);
            const val = if (signed and eq(u8, name, "checked_shl")) try self.signExtendFromType(raw_val, x.ty) else raw_val;
            const opt_ty = try self.tctx.internOption(self.gpa, x.ty);
            const slot = try self.emitEntryAlloca(16, 8);
            try b.store64(slot, ok, 0);
            try b.store64(slot, val, 8);
            return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
        }
        if (eq(u8, name, "checked_add_signed")) {
            const rhs_ty: TypeId = switch (x.ty) {
                typeck.TY_U8 => typeck.TY_I8,
                typeck.TY_U16 => typeck.TY_I16,
                typeck.TY_U32 => typeck.TY_I32,
                typeck.TY_USIZE => typeck.TY_ISIZE,
                else => typeck.TY_I64,
            };
            const bv = try self.signExtendFromType(try self.toScalar(try self.lowerExprWithHint(arg, rhs_ty)), rhs_ty);
            const sum = try self.wideBinary(.plus, try self.widen(x, typeck.TY_I128), try self.widen(.{ .kind = .scalar, .ty = rhs_ty, .val = bv }, typeck.TY_I128));
            const min_b = try self.const128(typeck.TY_I128, 0);
            const max_b = try self.const128(typeck.TY_I128, (@as(u128, 1) << @as(u7, @intCast(bits))) - 1);
            const ge_min = try b.cmp(.cmp_eq, (try self.wideBinary(.lt, sum, min_b)).val, try b.constU64(0));
            const le_max = try b.cmp(.cmp_eq, (try self.wideBinary(.gt, sum, max_b)).val, try b.constU64(0));
            const ok = try b.bitAnd(ge_min, le_max);
            const opt_ty = try self.tctx.internOption(self.gpa, x.ty);
            const slot = try self.emitEntryAlloca(16, 8);
            try b.store64(slot, ok, 0);
            try b.store64(slot, try self.maskToWidth(sum.val, x.ty), 8);
            return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
        }
        if (eq(u8, name, "wrapping_add") or eq(u8, name, "wrapping_sub") or eq(u8, name, "wrapping_mul")) {
            const av = try self.toScalar(x);
            const bv = try self.toScalar(try self.lowerExprWithHint(arg, x.ty));
            const raw = if (eq(u8, name, "wrapping_add"))
                try b.add(av, bv)
            else if (eq(u8, name, "wrapping_sub"))
                try b.sub(av, bv)
            else
                try b.mul(av, bv);
            const masked = try self.maskToWidth(raw, x.ty);
            return .{ .kind = .scalar, .ty = x.ty, .val = if (signed) try self.signExtendFromType(masked, x.ty) else masked };
        }
        if (eq(u8, name, "checked_add") or eq(u8, name, "checked_sub") or eq(u8, name, "checked_mul")) {
            const op_c: lexer.TokenTag = if (eq(u8, name, "checked_add")) .plus else if (eq(u8, name, "checked_sub")) .minus else .star;
            const rhs_v = try self.lowerExprWithHint(arg, x.ty);
            const wide_ty = if (!signed and op_c == .star) typeck.TY_U128 else typeck.TY_I128;
            const bound = @as(u128, 1) << (@as(u7, @intCast(bits)) - @as(u7, @intFromBool(signed)));
            const min_b = try self.const128(wide_ty, if (signed) 0 -% bound else 0);
            const max_b = try self.const128(wide_ty, bound - 1);
            const res128 = try self.wideBinary(op_c, try self.widen(x, wide_ty), try self.widen(rhs_v, wide_ty));
            const below = if (!signed and op_c == .star) try b.constU64(0) else (try self.wideBinary(.lt, res128, min_b)).val;
            const above = (try self.wideBinary(.gt, res128, max_b)).val;
            const ok = try b.cmp(.cmp_eq, try b.bitOr(below, above), try b.constU64(0));
            const val = if (signed) try self.signExtendFromType(res128.val, x.ty) else try self.maskToWidth(res128.val, x.ty);
            const opt_ty = try self.tctx.internOption(self.gpa, x.ty);
            const slot = try self.emitEntryAlloca(16, 8);
            try b.store64(slot, ok, 0);
            try b.store64(slot, val, 8);
            return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
        }
    }

    const sat = eq(u8, name, "saturating_add") or eq(u8, name, "saturating_sub") or eq(u8, name, "saturating_mul");
    const ovf = eq(u8, name, "overflowing_add") or eq(u8, name, "overflowing_sub") or eq(u8, name, "overflowing_mul");
    if (x.kind != .int128 and !sat and !ovf) return null;
    if (eq(u8, name, "pow")) return try self.pow128(x, try self.toScalar(try self.lowerExpr(arg)));
    const op: lexer.TokenTag = if (eq(u8, name, "checked_add") or eq(u8, name, "wrapping_add") or eq(u8, name, "saturating_add") or eq(u8, name, "overflowing_add"))
        .plus
    else if (eq(u8, name, "checked_sub") or eq(u8, name, "wrapping_sub") or eq(u8, name, "saturating_sub") or eq(u8, name, "overflowing_sub"))
        .minus
    else if (eq(u8, name, "checked_mul") or eq(u8, name, "wrapping_mul") or eq(u8, name, "saturating_mul") or eq(u8, name, "overflowing_mul"))
        .star
    else
        return null;
    const rhs = try self.lowerExprWithHint(arg, x.ty);
    if (x.kind != .int128) {
        const wide_ty = if (!signed and op == .star) typeck.TY_U128 else typeck.TY_I128;
        const bound = @as(u128, 1) << (@as(u7, @intCast(bits)) - @as(u7, @intFromBool(signed)));
        const min = try self.const128(wide_ty, if (signed) 0 -% bound else 0);
        const max = try self.const128(wide_ty, bound - 1);
        const res = try self.wideBinary(op, try self.widen(x, wide_ty), try self.widen(rhs, wide_ty));
        const below = if (!signed and op == .star) try b.constU64(0) else (try self.wideBinary(.lt, res, min)).val;
        const above = (try self.wideBinary(.gt, res, max)).val;
        if (ovf) {
            const wrapped = if (signed) try self.signExtendFromType(res.val, x.ty) else try self.maskToWidth(res.val, x.ty);
            return try self.tuplePair(.{ .kind = .scalar, .ty = x.ty, .val = wrapped }, .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.bitOr(below, above) });
        }
        const clamped = try b.select(.u64, below, min.val, try b.select(.u64, above, max.val, res.val));
        return Val{ .kind = .scalar, .ty = x.ty, .val = if (signed) try self.signExtendFromType(clamped, x.ty) else try self.maskToWidth(clamped, x.ty) };
    }
    const y = try self.widen(rhs, x.ty);
    if (std.mem.startsWith(u8, name, "wrapping_")) return try self.wideBinary(op, x, y);
    var carry: ValueId = undefined;
    const r = if (op == .star or signed)
        try self.wideBinary(op, x, y)
    else
        try self.wideAddSub(x, y, op == .minus, &carry);
    const z = try b.constU64(0);
    const overflow = if (op == .star) try self.mulOverflow128(x, y) else if (signed) blk: {
        const changed = try b.bitXor(x.len, r.len);
        const other = try b.bitXor(y.len, if (op == .plus) r.len else x.len);
        break :blk try b.cmp(.cmp_lt, try b.bitAnd(changed, other), z);
    } else carry;
    if (std.mem.startsWith(u8, name, "overflowing_"))
        return try self.tuplePair(r, .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = overflow });
    if (sat) {
        const neg_sign = if (op == .star) try b.bitXor(x.len, y.len) else x.len;
        const limit = if (signed) try self.select128(try b.cmp(.cmp_lt, neg_sign, z), try self.const128(x.ty, 1 << 127), try self.const128(x.ty, (1 << 127) - 1)) else try self.const128(x.ty, if (op == .plus or op == .star) std.math.maxInt(u128) else 0);
        return try self.select128(overflow, limit, r);
    }
    const option = try self.emitOptionSome(r, typeck.TY_ERROR);
    try b.store64(option.val, try b.cmp(.cmp_eq, overflow, z), 0);
    return option;
}

fn checkedNextMultiple(self: *FnLowerer, x: Val, rhs: Val) anyerror!Val {
    const b = &self.b;
    const wide = x.kind == .int128;
    const signed = self.tctx.isSigned(x.ty);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    var divisor = if (wide) try self.widen(rhs, x.ty) else rhs;
    const valid = try b.cmp(.cmp_ne, if (wide) try b.bitOr(divisor.val, divisor.len) else divisor.val, zero);
    // Substitute one before division so zero yields None without trapping.
    divisor.val = try b.select(.u64, valid, divisor.val, one);
    // A divisor of -1 always gives zero remainder, even at signed MIN.
    if (signed and !wide)
        divisor.val = try b.select(.u64, try b.cmp(.cmp_eq, divisor.val, try b.constU64(std.math.maxInt(u64))), one, divisor.val);
    const rem = if (wide) try self.wideBinaryMode(.percent, x, divisor, true) else try self.integerBinary(.percent, x.ty, x.val, divisor.val);
    const exact = try b.cmp(.cmp_eq, if (wide) try b.bitOr(rem.val, rem.len) else rem.val, zero);
    const negative = if (signed) try b.cmp(.cmp_lt, if (wide) divisor.len else divisor.val, zero) else zero;
    const opposite = if (signed) try b.cmp(.cmp_lt, try b.bitXor(if (wide) rem.len else rem.val, if (wide) divisor.len else divisor.val), zero) else zero;
    // For opposite signs, truncating division already rounds toward the desired multiple.
    const skip = try b.bitOr(exact, opposite);
    divisor.val = try b.select(.u64, skip, zero, divisor.val);
    if (wide) divisor.len = try b.select(.u64, skip, zero, divisor.len);
    const delta = if (wide) try self.wideBinary(.minus, divisor, rem) else try self.integerBinary(.minus, x.ty, divisor.val, rem.val);
    var sum = if (wide) try self.wideBinary(.plus, x, delta) else try self.integerBinary(.plus, x.ty, x.val, delta.val);
    if (!wide) sum.val = if (signed) try self.signExtendFromType(sum.val, x.ty) else try self.maskToWidth(sum.val, x.ty);
    const below = if (wide) (try self.wideBinary(.lt, sum, x)).val else try b.cmp(if (signed) .cmp_lt else .cmp_ult, sum.val, x.val);
    const above = if (!signed) zero else if (wide) (try self.wideBinary(.gt, sum, x)).val else try b.cmp(.cmp_lt, x.val, sum.val);
    const overflow = try b.select(.u64, negative, above, below);
    const option = try self.emitOptionSome(sum, typeck.TY_ERROR);
    try b.store64(option.val, try b.bitAnd(valid, try b.cmp(.cmp_eq, overflow, zero)), 0);
    return option;
}

fn transpose(self: *FnLowerer, src: ValueId, ty: TypeId, outer_option: bool) anyerror!Val {
    const inner = self.tctx.types.items(.a)[ty];
    const payload = self.tctx.types.items(.a)[inner];
    const err_ty = self.tctx.types.items(.b)[if (outer_option) inner else ty];
    const out_ty = if (outer_option)
        try self.tctx.internResult(self.gpa, try self.tctx.internOption(self.gpa, payload), err_ty)
    else
        try self.tctx.internOption(self.gpa, try self.tctx.internResult(self.gpa, payload, err_ty));
    const layout = self.tctx.layoutOf(out_ty);
    const out = try self.emitEntryAlloca(layout.size, layout.@"align");
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const nested = try b.createBlock();
    const none = try b.createBlock();
    const failed = try b.createBlock();
    const success = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ne, try b.load64(src, 0), zero), if (outer_option) nested else failed, if (outer_option) none else nested);
    b.switchToBlock(nested);
    try b.sealBlock(nested);
    try b.branch(try b.cmp(.cmp_ne, try b.load64(src, 8), zero), if (outer_option) failed else success, if (outer_option) success else none);

    b.switchToBlock(none);
    try b.sealBlock(none);
    try b.store64(out, zero, 0);
    if (outer_option) try b.store64(out, zero, 8);
    try b.jump(done);

    b.switchToBlock(failed);
    try b.sealBlock(failed);
    try b.store64(out, one, 0);
    if (!outer_option) try b.store64(out, one, 8);
    if (err_ty != typeck.TY_VOID)
        try self.emitStoreTyped(out, if (outer_option) 8 else 16, err_ty, try self.emitLoadTyped(src, if (outer_option) 16 else 8, err_ty));
    try b.jump(done);

    b.switchToBlock(success);
    try b.sealBlock(success);
    try b.store64(out, if (outer_option) zero else one, 0);
    try b.store64(out, if (outer_option) one else zero, 8);
    if (payload != typeck.TY_VOID)
        try self.emitStoreTyped(out, 16, payload, try self.emitLoadTyped(src, 16, payload));
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = out_ty, .val = out };
}

pub fn sequenceContains(self: *FnLowerer, seq: Val, elem: TypeId, target: Val) anyerror!Val {
    const check = try self.b.createBlock();
    const body = try self.b.createBlock();
    const done = try self.b.createBlock();
    const index = self.allocVarId();
    const found = self.allocVarId();
    const zero = try self.b.constU64(0);
    try self.b.writeVar(index, self.b.current_block, zero);
    try self.b.writeVar(found, self.b.current_block, zero);
    try self.b.jump(check);
    self.b.switchToBlock(check);
    const i = try self.b.readVar(index, check);
    try self.b.branch(try self.b.cmp(.cmp_ult, i, seq.len), body, done);
    self.b.switchToBlock(body);
    try self.b.sealBlock(body);
    const ptr = try self.b.gep(seq.val, i, @max(1, self.tctx.layoutOf(elem).size));
    const same = try self.emitGenericEq(try self.emitLoadTyped(ptr, 0, elem), target);
    try self.b.writeVar(found, self.b.current_block, same);
    try self.b.writeVar(index, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
    try self.b.branch(same, done, check);
    try self.b.sealBlock(check);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.readVar(found, done) };
}

pub const TrimPattern = union(enum) { substring: Val, chars: Val, predicate: Val };

pub fn trimPattern(self: *FnLowerer, view: *Val, pattern: TrimPattern, suffix: bool) anyerror!void {
    const header = try self.b.createBlock();
    const compare = try self.b.createBlock();
    const advance = try self.b.createBlock();
    const done = try self.b.createBlock();
    const removed = self.allocVarId();
    const zero = try self.b.constU64(0);
    const minimum = if (pattern == .substring) pattern.substring.len else try self.b.constU64(1);
    const nonempty = try self.b.cmp(.cmp_ne, minimum, zero);
    try self.b.writeVar(removed, self.b.current_block, zero);
    try self.b.jump(header);
    self.b.switchToBlock(header);
    const offset = try self.b.readVar(removed, header);
    const remaining = try self.b.sub(view.len, offset);
    try self.b.branch(try self.b.bitAnd(nonempty, try self.b.cmp(.cmp_ule, minimum, remaining)), compare, done);
    self.b.switchToBlock(compare);
    try self.b.sealBlock(compare);
    var start = if (suffix) try self.b.sub(remaining, minimum) else offset;
    var width = minimum;
    const same = if (pattern == .substring) blk: {
        const ptr = try self.b.add(view.val, start);
        break :blk try self.sequenceEq(.{ .kind = .slice, .ty = view.ty, .val = ptr, .len = minimum }, pattern.substring);
    } else blk: {
        // A valid str ends on a scalar boundary with at most three continuation bytes.
        if (suffix) {
            for (0..3) |_| {
                const byte = try self.b.load8(try self.b.gep(view.val, start, 1), 0);
                const continuation = try self.b.cmp(.cmp_eq, try self.b.bitAnd(byte, try self.b.constU64(0xc0)), try self.b.constU64(0x80));
                start = try self.b.sub(start, continuation);
            }
        }
        const scalar = try self.readScalarAt(try self.b.gep(view.val, start, 1));
        width = scalar.width;
        if (pattern == .chars)
            break :blk (try self.sequenceContains(pattern.chars, typeck.TY_CHAR, scalar.ch)).val;
        const env = pattern.predicate;
        const cid = self.tctx.types.items(.a)[self.tctx.derefAll(env.ty)];
        const record = &self.out.closures.items[cid];
        if (record.parse_target != null) return error.UnsupportedConstruct;
        const tree = record.macro_ast orelse &self.ws.files.items(.ast)[record.file_id];
        if (tree.closureInfo(record.node).param_count != 1) return error.UnsupportedConstruct;
        const callee = try ensureClosureFn(self.gpa, self.ws, self.res, self.tctx, self.out, cid, &.{typeck.TY_CHAR}, typeck.TY_BOOL, .environment);
        break :blk try self.toScalar(try self.emitPreEvaluatedCall(callee, env, &.{scalar.ch}));
    };
    try self.b.branch(same, advance, done);
    self.b.switchToBlock(advance);
    try self.b.sealBlock(advance);
    try self.b.writeVar(removed, advance, try self.b.add(offset, width));
    try self.b.jump(header);
    try self.b.sealBlock(header);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    if (!suffix) view.val = try self.b.add(view.val, offset);
    view.len = remaining;
}

pub fn sequenceEq(self: *FnLowerer, left: Val, right: Val) anyerror!ValueId {
    // A write through a generic wrapper can leave the caller's vec![]
    // element unresolved. Use the opposite operand's layout for that hole.
    const lhs = self.tctx.sliceElemType(left.ty) orelse typeck.TY_U8;
    const rhs = self.tctx.sliceElemType(right.ty) orelse typeck.TY_U8;
    const elem = if (lhs == typeck.TY_ERROR) rhs else lhs;
    const other = if (rhs == typeck.TY_ERROR) lhs else rhs;
    if (elem == typeck.TY_U8) {
        const eq_fn = try ensureBytesEqFn(self.gpa, self.out);
        return self.b.call(eq_fn, .u64, &.{ left.val, left.len, right.val, right.len });
    }
    const check = try self.b.createBlock();
    const body = try self.b.createBlock();
    const done = try self.b.createBlock();
    const index = self.allocVarId();
    const equal = self.allocVarId();
    const same_len = try self.b.cmp(.cmp_eq, left.len, right.len);
    try self.b.writeVar(equal, self.b.current_block, same_len);
    try self.b.writeVar(index, self.b.current_block, try self.b.constU64(0));
    try self.b.branch(same_len, check, done);
    self.b.switchToBlock(check);
    const i = try self.b.readVar(index, check);
    try self.b.branch(try self.b.cmp(.cmp_ult, i, left.len), body, done);
    self.b.switchToBlock(body);
    try self.b.sealBlock(body);
    const lp = try self.b.gep(left.val, i, @max(1, self.tctx.layoutOf(elem).size));
    const rp = try self.b.gep(right.val, i, @max(1, self.tctx.layoutOf(other).size));
    const same = try self.emitGenericEq(try self.emitLoadTyped(lp, 0, elem), try self.emitLoadTyped(rp, 0, other));
    try self.b.writeVar(equal, self.b.current_block, same);
    try self.b.writeVar(index, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
    try self.b.branch(same, check, done);
    try self.b.sealBlock(check);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return self.b.readVar(equal, done);
}

pub fn newVec(self: *FnLowerer, elem: TypeId) !Val {
    return self.newBuffer(try self.tctx.internVec(self.gpa, elem));
}

pub fn newDeque(self: *FnLowerer, elem: TypeId) !Val {
    return self.newBuffer(try self.tctx.internDeque(self.gpa, elem));
}

// Both push and assignment can fill the element hole of Vec<...Vec<_>>.
// The already emitted outer vector headers have a fixed layout.
pub fn refinesVecElem(self: *FnLowerer, expected: TypeId, inferred: TypeId) bool {
    var target = expected;
    var actual = inferred;
    while (target != actual and self.tctx.types.items(.tag)[target] == .vec_ty and
        self.tctx.types.items(.tag)[actual] == .vec_ty and
        self.tctx.types.items(.b)[target] != 1 and self.tctx.types.items(.b)[target] == self.tctx.types.items(.b)[actual])
    {
        target = self.bufferElem(target);
        actual = self.bufferElem(actual);
    }
    return target == typeck.TY_ERROR and actual != typeck.TY_ERROR;
}

pub fn inferVecReceiver(self: *FnLowerer, node: NodeIndex, recv: Val, elem: TypeId) !Val {
    if (elem == typeck.TY_ERROR) return error.UnsupportedConstruct;
    const ty = if (self.isDeque(recv.ty)) try self.tctx.internDeque(self.gpa, elem) else try self.tctx.internVec(self.gpa, elem);
    var pending = recv.pending_stride;
    const name = try self.localPathSym(node);
    if (name != .empty) {
        const i = self.localIndex(name) orelse return error.UnknownVariable;
        const local = &self.locals.items[i];
        if (local.ty != recv.ty or self.tctx.types.items(.tag)[local.ty] != .vec_ty) return error.UnsupportedConstruct;
        local.ty = ty;
        pending = local.pending_stride;
        local.pending_stride = null;
    } else if (node != parser.null_node) {
        // A Vec header has a fixed layout. Refining a borrowed empty
        // vector can therefore update its owning map without moving entries.
        const a = self.ast();
        const lhs = a.nodes.items(.lhs);
        const main = a.nodes.items(.main_tok);
        var base = node;
        for ([_][]const u8{ "unwrap", "get_mut" }) |method| {
            if (a.nodes.items(.tag)[base] != .expr_method_call or
                !std.mem.eql(u8, self.tokSlice(main[base]), method)) break;
            base = lhs[base];
        } else {
            if (self.localIndex(try self.localPathSym(base))) |i| {
                const local = &self.locals.items[i];
                const types = &self.tctx.types;
                if (types.items(.tag)[local.ty] == .map_ty and types.items(.b)[local.ty] == self.tctx.derefAll(recv.ty))
                    local.ty = try self.tctx.internMap(self.gpa, types.items(.a)[local.ty], ty);
            }
        }
    }
    if (pending) |fixup| {
        const stride = switch (fixup) {
            .reserve => |id| id,
            // Aggregate elements need deep cloning, not a byte copy.
            .clone => |id| if (self.tctx.isAggregate(elem)) return error.UnsupportedConstruct else id,
        };
        self.b.insts.set(stride, ssa.Inst.makeConst(.u64, @max(1, self.tctx.layoutOf(elem).size)));
    }
    return .{ .kind = .agg_ptr, .val = recv.val, .ty = ty };
}

pub fn truncateVec(self: *FnLowerer, vec: Val, elem: TypeId, len: ValueId, keep: ValueId) !void {
    const b = &self.b;
    try b.store64(vec.val, keep, 8);
    if (self.mayNeedDrop(elem)) {
        const tail = try b.gep(try b.load64(vec.val, 0), keep, @max(1, self.tctx.layoutOf(elem).size));
        try self.dropSequence(tail, try b.sub(len, keep), null, elem);
    }
}

pub fn resizeVec(self: *FnLowerer, vec: Val, elem: TypeId, n: ValueId, arg: NodeIndex, input: ?Val) anyerror!void {
    const b = &self.b;
    // Evaluate the seed even on shrink and detach it before reallocation.
    const seed: ?Val = if (input) |raw| blk: {
        const v = try self.coercePair(raw, elem);
        break :blk if (v.kind == .agg_ptr) try self.emitSnapshot(v.val, elem) else v;
    } else null;
    const len = try b.load64(vec.val, 8);
    const grow = try b.createBlock();
    const shrink = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, len, n), grow, shrink);
    b.switchToBlock(shrink);
    try b.sealBlock(shrink);
    try self.truncateVec(vec, elem, len, n);
    if (seed) |value| try self.dropValue(value);
    try b.jump(done);

    b.switchToBlock(grow);
    try b.sealBlock(grow);
    _ = try self.reserveVec(vec, elem, try b.sub(n, len));
    const ptr = try b.load64(vec.val, 0);
    try self.fillRange(ptr, elem, len, n, if (seed) |value| .{ .value = value } else .{ .generator = arg }, vec.val);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub const FillSource = union(enum) { value: Val, generator: NodeIndex };

// A Vec grows into uninitialized storage. A slice replaces live elements.
pub fn fillRange(self: *FnLowerer, ptr: ValueId, elem: TypeId, len: ValueId, n: ValueId, source: FillSource, header: ?ValueId) anyerror!void {
    const b = &self.b;
    const drop_old = header == null and self.mayNeedDrop(elem);
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    const one = try b.constU64(1);
    // Rust moves the original value into the last slot.
    const end = if (source == .value) try b.sub(n, one) else n;
    const check = try b.createBlock();
    const body = try b.createBlock();
    const finish = try b.createBlock();
    const index = self.allocVarId();
    try b.writeVar(index, b.current_block, len);
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.readVar(index, check);
    try b.branch(try b.cmp(.cmp_ult, i, end), body, finish);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const item = switch (source) {
        .value => |value| try self.emitDeepClone(value, elem),
        .generator => |node| try self.invokeInlineCallableZero(node, elem),
    };
    const slot = try b.gep(ptr, i, stride);
    if (drop_old) try self.visitField(null, slot, 0, elem);
    try self.emitStoreTyped(slot, 0, elem, item);
    const next = try b.add(i, one);
    if (header) |vec| try b.store64(vec, next, 8);
    try b.writeVar(index, b.current_block, next);
    try b.jump(check);
    try b.sealBlock(check);
    b.switchToBlock(finish);
    try b.sealBlock(finish);
    if (source == .value) {
        const last = try b.gep(ptr, end, stride);
        if (drop_old) try self.visitField(null, last, 0, elem);
        try self.emitStoreTyped(last, 0, elem, source.value);
        if (header) |vec| try b.store64(vec, n, 8);
    }
}

pub fn changeVecCapacity(self: *FnLowerer, vec: Val, amount: ValueId, grow: bool) anyerror!void {
    const b = &self.b;
    const elem = self.bufferElem(vec.ty);
    const len = try b.load64(vec.val, 8);
    const cap = try b.load64(vec.val, 16);
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    const target = if (grow) blk: {
        const needed = try b.add(len, amount);
        try self.emitBoundsCheck(try b.cmp(.cmp_ule, len, needed));
        try self.emitBoundsCheck(try b.cmp(.cmp_ule, needed, try b.constU64(@as(u64, std.math.maxInt(i64)) / stride)));
        break :blk needed;
    } else try b.select(.u64, try b.cmp(.cmp_ult, amount, len), len, amount);
    const needed_change = if (grow) try b.cmp(.cmp_ult, cap, target) else try b.cmp(.cmp_ult, target, cap);
    try replaceStorage(self, vec, cap, target, needed_change);
}

fn linearizeDeque(self: *FnLowerer, vec: Val) !void {
    const b = &self.b;
    const cap = try b.load64(vec.val, 16);
    try replaceStorage(self, vec, cap, cap, try b.load64(vec.val, 24));
}

fn replaceStorage(self: *FnLowerer, vec: Val, cap: ValueId, target: ValueId, needed: ValueId) anyerror!void {
    const b = &self.b;
    const elem = self.bufferElem(vec.ty);
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    const replace = try b.createBlock();
    const allocate = try b.createBlock();
    const commit = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(needed, replace, done);
    b.switchToBlock(replace);
    try b.sealBlock(replace);
    const next = try self.newBuffer(self.tctx.derefAll(vec.ty));
    try b.branch(target, allocate, commit);
    b.switchToBlock(allocate);
    try b.sealBlock(allocate);
    const bytes = try b.mul(target, try b.constU64(stride));
    try b.store64(next.val, try b.call(try self.helper(.box_alloc), .ptr, &.{bytes}), 0);
    try b.store64(next.val, target, 16);
    if (self.isDeque(vec.ty)) {
        for (try self.dequeSlices(vec)) |run| try self.extendBuffer(next, run, .move);
    } else try self.extendBuffer(next, vec, .move);
    try b.jump(commit);
    b.switchToBlock(commit);
    try b.sealBlock(commit);
    // The new mapping owns all live elements. Release only the old storage.
    try self.dropSequence(try b.load64(vec.val, 0), try b.constU64(0), cap, elem);
    try self.emitCopyBytes(vec.val, next.val, if (self.isDeque(vec.ty)) 32 else 24);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub fn reserveVec(self: *FnLowerer, vec: Val, elem: TypeId, count: ValueId) !ValueId {
    const stride = try self.b.constU64(@max(1, self.tctx.layoutOf(elem).size));
    _ = try self.b.call(try self.helper(.vec_reserve_elem), .void, &.{ vec.val, stride, count });
    return stride;
}

pub fn isDeque(self: *FnLowerer, ty: TypeId) bool {
    const base = self.tctx.derefAll(ty);
    return base < self.tctx.types.len and self.tctx.types.items(.tag)[base] == .vec_ty and self.tctx.types.items(.b)[base] == 2;
}

// Logical offsets through len cross the allocation boundary at most once.
pub fn dequeIndex(self: *FnLowerer, vec: Val, index: ValueId) !ValueId {
    const b = &self.b;
    const head = try b.load64(vec.val, 24);
    const room = try b.sub(try b.load64(vec.val, 16), head);
    return b.select(.u64, try b.cmp(.cmp_ult, index, room), try b.add(head, index), try b.sub(index, room));
}

pub fn dequePtr(self: *FnLowerer, vec: Val, index: ValueId) !ValueId {
    const stride = @max(1, self.tctx.layoutOf(self.bufferElem(vec.ty)).size);
    return self.b.gep(try self.b.load64(vec.val, 0), try self.dequeIndex(vec, index), stride);
}

fn growFullDeque(self: *FnLowerer, vec: Val, len: ValueId) !void {
    const b = &self.b;
    const elem = self.bufferElem(vec.ty);
    const cap = try b.load64(vec.val, 16);
    const head = try b.load64(vec.val, 24);
    const one = try b.constU64(1);
    const grow = try b.createBlock();
    const insert = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, len, cap), grow, insert);
    b.switchToBlock(grow);
    try b.sealBlock(grow);
    // Only grow a full ring. Vec reserve copies every physical slot and
    // at least doubles capacity, so [0, head) fits past the old end.
    const stride = try self.reserveVec(vec, elem, one);
    const data = try b.load64(vec.val, 0);
    const tail = try b.gep(data, cap, @max(1, self.tctx.layoutOf(elem).size));
    try self.moveBytes(tail, data, try b.mul(head, stride), null);
    try b.jump(insert);
    b.switchToBlock(insert);
    try b.sealBlock(insert);
}

pub fn pushDeque(self: *FnLowerer, vec: Val, input: Val, front: bool) !void {
    const b = &self.b;
    const elem = self.bufferElem(vec.ty);
    const value = if (input.kind == .agg_ptr) try self.emitSnapshot(input.val, elem) else input;
    const len = try b.load64(vec.val, 8);
    try growFullDeque(self, vec, len);
    const head = try b.load64(vec.val, 24);
    const one = try b.constU64(1);
    const zero = try b.constU64(0);
    if (front) {
        const end = try b.select(.u64, try b.cmp(.cmp_eq, head, zero), try b.load64(vec.val, 16), head);
        try b.store64(vec.val, try b.sub(end, one), 24);
    }
    try self.emitStoreTyped(try self.dequePtr(vec, if (front) zero else len), 0, elem, value);
    try b.store64(vec.val, try b.add(len, one), 8);
}

// Traverse the affected logical suffix in overlap-safe order, even across head.
fn editDequeTail(self: *FnLowerer, vec: Val, start: ValueId, end: ValueId, action: enum { insert, remove, drop }) anyerror!void {
    const b = &self.b;
    const elem = self.bufferElem(vec.ty);
    const cursor = self.allocVarId();
    const check = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const reverse = action == .insert;
    const one = try b.constU64(1);
    try b.writeVar(cursor, b.current_block, if (reverse) end else start);
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.readVar(cursor, check);
    try b.branch(try b.cmp(.cmp_ult, if (reverse) start else i, if (reverse) i else end), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const ptr = try self.dequePtr(vec, i);
    if (action == .drop) {
        try self.visitField(null, ptr, 0, elem);
    } else {
        const other = try self.dequePtr(vec, try b.sub(i, one));
        try self.emitCopyBytes(if (reverse) ptr else other, if (reverse) other else ptr, self.tctx.layoutOf(elem).size);
    }
    try b.writeVar(cursor, b.current_block, if (reverse) try b.sub(i, one) else try b.add(i, one));
    try b.jump(check);
    try b.sealBlock(check);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub fn dequeMethod(self: *FnLowerer, node: NodeIndex, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const eq = std.mem.eql;
    const elem = self.bufferElem(recv.ty);
    const b = &self.b;
    if (args.len == 1 and (eq(u8, name, "push_front") or eq(u8, name, "push_back"))) {
        const value = try self.lowerExprWithHint(args[0], elem);
        const dest = if (self.refinesVecElem(elem, value.ty)) try self.inferVecReceiver(node, recv, value.ty) else recv;
        try self.pushDeque(dest, value, eq(u8, name, "push_front"));
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    if (eq(u8, name, "iter") or eq(u8, name, "iter_mut") or eq(u8, name, "into_iter")) return null;
    const unit = Val{ .kind = .void_val, .ty = typeck.TY_VOID };
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    if (args.len == 0) {
        if (eq(u8, name, "len") or eq(u8, name, "capacity"))
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try b.load64(recv.val, if (eq(u8, name, "len")) 8 else 16) };
        if (eq(u8, name, "is_empty"))
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_eq, try b.load64(recv.val, 8), zero) };
        if (eq(u8, name, "as_slices")) {
            var runs = try self.dequeSlices(recv);
            const view = try self.tctx.internRef(self.gpa, runs[0].ty, false);
            runs[0].ty = view;
            runs[1].ty = view;
            return try self.tuplePair(runs[0], runs[1]);
        }
        if (eq(u8, name, "make_contiguous")) {
            try linearizeDeque(self, recv);
            const ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), true);
            return .{ .kind = .slice, .ty = ty, .val = try b.load64(recv.val, 0), .len = try b.load64(recv.val, 8) };
        }
    }
    if ((args.len == 0 and eq(u8, name, "clear")) or (args.len == 1 and eq(u8, name, "truncate"))) {
        const n = if (args.len == 0) zero else try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
        const old = try b.load64(recv.val, 8);
        const kept = try b.select(.u64, try b.cmp(.cmp_ult, n, old), n, old);
        try b.store64(recv.val, kept, 8);
        if (self.mayNeedDrop(elem)) try editDequeTail(self, recv, kept, old, .drop);
        try b.store64(recv.val, try b.select(.u64, kept, try b.load64(recv.val, 24), zero), 24);
        return unit;
    }
    if (args.len == 1 and eq(u8, name, "contains")) {
        const target = try lowerArgument(self, args[0], try self.tctx.internRef(self.gpa, elem, false)) orelse return try self.poisonVal();
        const runs = try self.dequeSlices(recv);
        const first = try self.sequenceContains(runs[0], elem, target);
        const check_second = try b.createBlock();
        const done = try b.createBlock();
        const found = self.allocVarId();
        try b.writeVar(found, b.current_block, first.val);
        try b.branch(first.val, done, check_second);
        b.switchToBlock(check_second);
        try b.sealBlock(check_second);
        const second = try self.sequenceContains(runs[1], elem, target);
        try b.writeVar(found, b.current_block, second.val);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.readVar(found, done) };
    }
    if (args.len == 2 and eq(u8, name, "swap")) {
        const i = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
        const j = try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_USIZE));
        const count = try b.load64(recv.val, 8);
        try self.emitBoundsCheck(try b.cmp(.cmp_ult, i, count));
        try self.emitBoundsCheck(try b.cmp(.cmp_ult, j, count));
        const layout = self.tctx.layoutOf(elem);
        if (layout.size != 0) {
            const tmp = try self.emitEntryAlloca(layout.size, layout.@"align");
            try emitSwapBytes(self, try self.dequePtr(recv, i), try self.dequePtr(recv, j), tmp, layout.size);
        }
        return unit;
    }
    if (args.len == 2 and eq(u8, name, "insert")) {
        const i = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
        const input = try lowerArgument(self, args[1], elem) orelse return try self.poisonVal();
        const dest = if (self.refinesVecElem(elem, input.ty)) try self.inferVecReceiver(node, recv, input.ty) else recv;
        const item = self.bufferElem(dest.ty);
        const value = if (input.kind == .agg_ptr) try self.emitSnapshot(input.val, item) else input;
        const count = try b.load64(dest.val, 8);
        try self.emitBoundsCheck(try b.cmp(.cmp_ule, i, count));
        try growFullDeque(self, dest, count);
        try editDequeTail(self, dest, i, count, .insert);
        try self.emitStoreTyped(try self.dequePtr(dest, i), 0, item, value);
        try b.store64(dest.val, try b.add(count, one), 8);
        return unit;
    }
    if (args.len == 1 and eq(u8, name, "append")) {
        const hint = try self.tctx.internRef(self.gpa, self.tctx.derefAll(recv.ty), true);
        const other = try lowerArgument(self, args[0], hint) orelse return try self.poisonVal();
        if (!self.isDeque(other.ty)) return error.UnsupportedConstruct;
        const item = self.bufferElem(other.ty);
        const dest = if (self.refinesVecElem(elem, item)) try self.inferVecReceiver(node, recv, item) else recv;
        if (self.bufferElem(dest.ty) != item) return error.UnsupportedConstruct;
        try linearizeDeque(self, dest);
        for (try self.dequeSlices(other)) |run| try self.extendBuffer(dest, run, .move);
        try b.store64(other.val, zero, 8);
        try b.store64(other.val, zero, 24);
        return unit;
    }
    const fallible = eq(u8, name, "try_reserve") or eq(u8, name, "try_reserve_exact");
    const reserve = fallible or eq(u8, name, "reserve") or eq(u8, name, "reserve_exact");
    if ((args.len == 1 and (reserve or eq(u8, name, "shrink_to"))) or (args.len == 0 and eq(u8, name, "shrink_to_fit"))) {
        const amount = if (args.len == 0) zero else try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE));
        if (elem == typeck.TY_ERROR) {
            if (reserve) {
                const i = self.localIndex(try self.localPathSym(node)) orelse return error.UnsupportedConstruct;
                if (self.locals.items[i].pending_stride != null) return error.UnsupportedConstruct;
                self.locals.items[i].pending_stride = .{ .reserve = try self.reserveVec(recv, elem, amount) };
            }
        } else try self.changeVecCapacity(recv, amount, reserve);
        if (fallible) return try self.emitResultOk(unit, try self.tctx.internResult(self.gpa, typeck.TY_VOID, typeck.TY_VOID));
        return unit;
    }
    const remove = eq(u8, name, "remove");
    const pop = remove or eq(u8, name, "pop_front") or eq(u8, name, "pop_back");
    const back = eq(u8, name, "back") or eq(u8, name, "back_mut") or eq(u8, name, "pop_back");
    const get = remove or eq(u8, name, "get") or eq(u8, name, "get_mut");
    if (get) {
        if (args.len != 1) return error.UnsupportedConstruct;
    } else if (args.len != 0 or !(pop or back or eq(u8, name, "front") or eq(u8, name, "front_mut"))) return null;

    const offset = if (get) try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_USIZE)) else zero;
    const len = try b.load64(recv.val, 8);
    const present = try b.cmp(.cmp_ult, offset, len);
    const last = try b.sub(len, one);
    const ptr = try self.dequePtr(recv, try b.select(.u64, present, if (back) last else offset, zero));
    if (!pop) {
        const ref = try self.tctx.internRef(self.gpa, elem, std.mem.endsWith(u8, name, "_mut"));
        return try self.emitTaggedOption(.{ .kind = .scalar, .ty = ref, .val = ptr }, ref, present);
    }
    const result = try self.emitOptionNone(try self.tctx.internOption(self.gpa, elem));
    const some = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(present, some, done);
    b.switchToBlock(some);
    try b.sealBlock(some);
    try b.store64(result.val, one, 0);
    try self.emitStoreTyped(result.val, 8, elem, try self.emitLoadTyped(ptr, 0, elem));
    if (remove) {
        try editDequeTail(self, recv, try b.add(offset, one), len, .remove);
    } else if (!back) try b.store64(recv.val, try self.dequeIndex(recv, one), 24);
    try b.store64(recv.val, last, 8);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}

pub fn pushVec(self: *FnLowerer, vec: Val, value_in: Val) !void {
    const elem = self.bufferElem(vec.ty);
    if (elem == typeck.TY_U8) {
        _ = try self.b.call(try ensureVecPushFn(self.gpa, self.out), .void, &.{ vec.val, value_in.val });
        return;
    }
    // Snapshot aggregate values before reserveVec so `v.push(v[0])` cannot alias a grown/unmapped buffer.
    const value: Val = if (value_in.kind == .agg_ptr) blk: {
        const layout = self.tctx.layoutOf(elem);
        const tmp = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
        try self.emitCopyBytes(tmp, value_in.val, layout.size);
        break :blk .{ .kind = .agg_ptr, .ty = value_in.ty, .val = tmp };
    } else value_in;
    const one = try self.b.constU64(1);
    _ = try self.reserveVec(vec, elem, one);
    const len = try self.b.load64(vec.val, 8);
    const dest = try self.b.gep(try self.b.load64(vec.val, 0), len, @max(1, self.tctx.layoutOf(elem).size));
    try self.emitStoreTyped(dest, 0, elem, value);
    try self.b.store64(vec.val, try self.b.add(len, one), 8);
}

pub fn pushChar(self: *FnLowerer, vec: Val, cp: ValueId) !void {
    try self.extendVec(vec, try self.charBytes(cp));
}

pub fn charBytes(self: *FnLowerer, cp: ValueId) !Val {
    const buf = try self.emitEntryAlloca(4, 1);
    var width = try self.b.constU64(1);
    var first = cp;
    inline for (.{ 0x80, 0x800, 0x10000 }, .{ 0xc0, 0xe0, 0xf0 }, 1..) |limit, prefix, n| {
        const longer = try self.b.cmp(.cmp_ule, try self.b.constU64(limit), cp);
        width = try self.b.select(.u64, longer, try self.b.constU64(n + 1), width);
        const lead = try self.b.bitOr(try self.b.constU64(prefix), try self.b.lsr(cp, try self.b.constU64(n * 6)));
        first = try self.b.select(.u64, longer, lead, first);
    }
    try self.b.store8(buf, first, 0);
    inline for (1..4) |i| {
        const pos = try self.b.constU64(i + 1);
        const remaining = try self.b.select(.u64, try self.b.cmp(.cmp_ult, width, pos), try self.b.constU64(0), try self.b.sub(width, pos));
        const shift = try self.b.mul(remaining, try self.b.constU64(6));
        const bits = try self.b.bitAnd(try self.b.lsr(cp, shift), try self.b.constU64(63));
        try self.b.store8(buf, try self.b.bitOr(bits, try self.b.constU64(128)), i);
    }
    return .{ .kind = .slice, .val = buf, .len = width, .ty = typeck.TY_SLICE_U8 };
}

/// Split the live range at the allocation boundary. The second run
/// always starts at the allocation base, even when its length is zero.
pub fn dequeSlices(self: *FnLowerer, vec: Val) ![2]Val {
    const b = &self.b;
    const elem = self.bufferElem(vec.ty);
    const slice = try self.tctx.internSlice(self.gpa, elem);
    const ptr = try b.load64(vec.val, 0);
    const len = try b.load64(vec.val, 8);
    const cap = try b.load64(vec.val, 16);
    const head = try b.load64(vec.val, 24);
    const room = try b.sub(cap, head);
    const first = try b.select(.u64, try b.cmp(.cmp_ult, len, room), len, room);
    const start = try b.gep(ptr, head, @max(1, self.tctx.layoutOf(elem).size));
    return .{
        .{ .kind = .slice, .ty = slice, .val = start, .len = first },
        .{ .kind = .slice, .ty = slice, .val = ptr, .len = try b.sub(len, first) },
    };
}

pub fn transformBytes(self: *FnLowerer, comptime op: Helper, source: Val) !Val {
    const sl = try self.coerceToByteSlice(source);
    const ty = switch (op) {
        .lowercase, .bstr_escape => try self.tctx.internString(self.gpa),
        .bstr_unescape => try self.tctx.internVec(self.gpa, typeck.TY_U8),
        else => @compileError("expected a byte transform"),
    };
    const out = try self.emitEntryAlloca(24, 8);
    _ = try self.b.call(try self.helper(op), .void, &.{ out, sl.val, sl.len });
    return .{ .kind = .agg_ptr, .ty = ty, .val = out };
}

pub fn replaceVecRange(self: *FnLowerer, vec: Val, dst: Val, removed: Val, replacement: ?NodeIndex, hint: TypeId) anyerror!Val {
    const b = &self.b;
    const elem = self.bufferElem(vec.ty);
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    const zero = try b.constU64(0);
    // Exhaust adapters before moving the tail. A plain owned Vec already
    // has the exact contiguous layout needed by the replacement.
    const items: ?Val = if (replacement) |node| blk: {
        if (self.tctx.types.items(.tag)[vec.ty] == .string_ty) {
            const str = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
            const text = (try lowerArgument(self, node, str)) orelse return self.poisonVal();
            break :blk try self.moveBuffer(vec.ty, text);
        }
        const value = try self.lowerExprWithHint(node, vec.ty);
        if (value.ty == vec.ty) break :blk value;
        const tmp = try self.newVec(elem);
        _ = try self.consumeIterator(try self.forIterator(value), .{ .extend = tmp }, typeck.TY_VOID);
        break :blk tmp;
    } else null;
    var result: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
    if (hint == typeck.TY_VOID) {
        try self.dropSequence(removed.val, removed.len, null, elem);
    } else {
        result = try self.vecIntoIter(try self.moveBuffer(vec.ty, removed), elem);
    }
    // Save offsets, never pointers, across reserve. A growing gap requires
    // a backwards move so the overlapping tail isn't overwritten.
    const offset = try b.sub(removed.val, dst.val);
    const tail_bytes = try b.sub(try b.gep(dst.val, dst.len, stride), try b.gep(removed.val, removed.len, stride));
    const count = if (items) |v| try b.load64(v.val, 8) else zero;
    const grow = try b.cmp(.cmp_ult, removed.len, count);
    if (items != null) _ = try self.reserveVec(vec, elem, try b.select(.u64, grow, try b.sub(count, removed.len), zero));
    const gap = try b.gep(try b.load64(vec.val, 0), offset, 1);
    try self.moveBytes(try b.gep(gap, count, stride), try b.gep(gap, removed.len, stride), tail_bytes, grow);
    if (items) |v| {
        try self.moveBytes(gap, try b.load64(v.val, 0), try b.mul(count, try b.constU64(stride)), null);
        try b.store64(v.val, zero, 8);
        try self.dropValue(v);
    }
    try b.store64(vec.val, try b.add(try b.sub(dst.len, removed.len), count), 8);
    return result;
}

pub fn moveBytes(self: *FnLowerer, dest: ValueId, source: ValueId, total_bytes: ValueId, backwards: ?ValueId) !void {
    const iv = self.allocVarId();
    try self.b.writeVar(iv, self.b.current_block, try self.b.constU64(0));
    // Reverse moves consume high words first, leaving a short prefix.
    inline for (.{ 8, 1 }) |width| {
        const step = try self.b.constU64(width);
        const hdr = try self.b.createBlock();
        const body = try self.b.createBlock();
        const done = try self.b.createBlock();
        try self.b.jump(hdr);
        self.b.switchToBlock(hdr);
        const cur = try self.b.readVar(iv, hdr);
        try self.b.branch(try self.b.cmp(.cmp_ult, try self.b.sub(total_bytes, cur), step), done, body);
        self.b.switchToBlock(body);
        try self.b.sealBlock(body);
        const next = try self.b.add(cur, step);
        const index = if (backwards) |rev| try self.b.select(.u64, rev, try self.b.sub(total_bytes, next), cur) else cur;
        const src = try self.b.gep(source, index, 1);
        const dst = try self.b.gep(dest, index, 1);
        if (width == 8) {
            try self.b.store64(dst, try self.b.load64(src, 0), 0);
        } else {
            try self.b.store8(dst, try self.b.load8(src, 0), 0);
        }
        try self.b.writeVar(iv, self.b.current_block, next);
        try self.b.jump(hdr);
        try self.b.sealBlock(hdr);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
    }
}

pub fn copyBuffer(self: *FnLowerer, ty: TypeId, source: Val) !Val {
    var vec = try self.newBuffer(ty);
    if (self.bufferElem(ty) == typeck.TY_ERROR) {
        // A loop may clone an initially empty vector before the first
        // push reveals its element type. Copy the current contents (which
        // can be nonempty on backedges) using the same deferred stride
        // as with_capacity, then restore length and capacity in elements.
        const stride = try self.b.constU64(1);
        vec.pending_stride = .{ .clone = stride };
        const data = try self.b.load64(source.val, 0);
        const len = try self.b.load64(source.val, 8);
        const bytes = try self.b.mul(len, stride);
        _ = try self.b.call(try ensureVecExtendFn(self.gpa, self.out), .void, &.{ vec.val, data, bytes });
        const capacity = try self.b.load64(vec.val, 16);
        try self.b.store64(vec.val, len, 8);
        try self.b.store64(vec.val, try self.b.udiv(capacity, stride), 16);
        return vec;
    }
    try self.extendVec(vec, source);
    return vec;
}

pub fn joinStrings(self: *FnLowerer, recv: Val, elem: TypeId, separator: Val) !Val {
    const items = try self.coerceToByteSlice(recv);
    const sep = try self.coerceToByteSlice(separator);
    const result = try self.newBuffer(try self.tctx.internString(self.gpa));
    const b = &self.b;
    const check = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const index = self.allocVarId();
    const zero = try b.constU64(0);
    try b.writeVar(index, b.current_block, zero);
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.readVar(index, check);
    try b.branch(try b.cmp(.cmp_ult, i, items.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    var prefix = sep;
    prefix.len = try b.select(.u64, try b.cmp(.cmp_ne, i, zero), sep.len, zero);
    try self.extendVec(result, prefix);
    // Both String and &str begin with the data pointer and byte length.
    const ptr = try b.gep(items.val, i, self.tctx.layoutOf(elem).size);
    try self.extendVec(result, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.load64(ptr, 0), .len = try b.load64(ptr, 8) });
    try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(check);
    try b.sealBlock(check);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}

pub fn extendVec(self: *FnLowerer, vec: Val, source: Val) !void {
    return self.extendBuffer(vec, source, .clone);
}

/// The caller must exclude the moved range from the original owner's length.
pub fn moveBuffer(self: *FnLowerer, ty: TypeId, source: Val) !Val {
    if (self.bufferElem(ty) == typeck.TY_ERROR) return error.UnsupportedConstruct;
    const result = try self.newBuffer(ty);
    try self.extendBuffer(result, source, .move);
    return result;
}

pub const ElementTransfer = enum { clone, move };

pub fn extendBuffer(self: *FnLowerer, vec: Val, source: Val, mode: ElementTransfer) !void {
    const sl = try self.coerceToByteSlice(source);
    const elem = self.bufferElem(vec.ty);
    if (elem == typeck.TY_U8) {
        _ = try self.b.call(try ensureVecExtendFn(self.gpa, self.out), .void, &.{ vec.val, sl.val, sl.len });
        return;
    }
    _ = try self.reserveVec(vec, elem, sl.len);
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    const len = try self.b.load64(vec.val, 8);
    const dest = try self.b.gep(try self.b.load64(vec.val, 0), len, stride);
    try self.transferElements(dest, sl, elem, mode);
    try self.b.store64(vec.val, try self.b.add(len, sl.len), 8);
}

pub fn transferElements(self: *FnLowerer, dest: ValueId, sl: Val, elem: TypeId, mode: ElementTransfer) anyerror!void {
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    const check = try self.b.createBlock();
    const body = try self.b.createBlock();
    const done = try self.b.createBlock();
    const index = self.allocVarId();
    try self.b.writeVar(index, self.b.current_block, try self.b.constU64(0));
    try self.b.jump(check);
    self.b.switchToBlock(check);
    const i = try self.b.readVar(index, check);
    try self.b.branch(try self.b.cmp(.cmp_ult, i, sl.len), body, done);
    self.b.switchToBlock(body);
    try self.b.sealBlock(body);
    const src_elem = try self.b.gep(sl.val, i, stride);
    const dst_elem = try self.b.gep(dest, i, stride);
    switch (mode) {
        .clone => try self.visitField(dst_elem, src_elem, 0, elem),
        .move => try self.emitCopyBytes(dst_elem, src_elem, stride),
    }
    try self.b.writeVar(index, self.b.current_block, try self.b.add(i, try self.b.constU64(1)));
    try self.b.jump(check);
    try self.b.sealBlock(check);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
}

// Borrow valid input. On the first error, start an owned buffer and
// consume one maximal invalid subsequence per replacement character.
pub fn lossyUtf8(self: *FnLowerer, bytes: Val) !Val {
    const b = &self.b;
    const validate = try self.helper(.utf8_error);
    const zero = try b.constU64(0);
    const success = try b.constU64(std.math.maxInt(u64));
    const slot = try self.emitEntryAlloca(32, 8);
    try b.store64(slot, zero, 0);
    try b.store64(slot, bytes.val, 8);
    try b.store64(slot, bytes.len, 16);
    try b.store64(slot, zero, 24);
    const init = try b.createBlock();
    const replace = try b.createBlock();
    const tail = try b.createBlock();
    const done = try b.createBlock();
    const first = try b.call(validate, .u64, &.{ bytes.val, bytes.len });
    try b.branch(try b.cmp(.cmp_eq, first, success), done, init);
    b.switchToBlock(init);
    try b.sealBlock(init);
    const dest = try self.newBuffer(try self.tctx.internString(self.gpa));
    const replacement = try self.literalBytes("\u{fffd}", typeck.TY_SLICE_U8);
    const offset = self.allocVarId();
    const detail = self.allocVarId();
    try b.writeVar(offset, init, zero);
    try b.writeVar(detail, init, first);
    try b.jump(replace);
    b.switchToBlock(replace);
    const pos = try b.readVar(offset, replace);
    const failure = try b.readVar(detail, replace);
    const prefix = try b.lsr(failure, try b.constU64(2));
    const skip = try b.bitAnd(failure, try b.constU64(3));
    try self.extendVec(dest, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.gep(bytes.val, pos, 1), .len = prefix });
    try self.extendVec(dest, replacement);
    // A truncated final character consumes the entire remaining suffix.
    const next = try b.select(.u64, try b.cmp(.cmp_eq, skip, zero), bytes.len, try b.add(pos, try b.add(prefix, skip)));
    const rest = Val{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.gep(bytes.val, next, 1), .len = try b.sub(bytes.len, next) };
    const result = try b.call(validate, .u64, &.{ rest.val, rest.len });
    try b.writeVar(offset, replace, next);
    try b.writeVar(detail, replace, result);
    try b.branch(try b.cmp(.cmp_eq, result, success), tail, replace);
    try b.sealBlock(replace);
    b.switchToBlock(tail);
    try b.sealBlock(tail);
    try self.extendVec(dest, rest);
    try b.store64(slot, try b.constU64(1), 0);
    try self.emitCopyBytes(try b.gep(slot, try b.constU64(8), 1), dest.val, 24);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internCow(self.gpa, typeck.TY_STR), .val = slot };
}

pub fn makeCow(self: *FnLowerer, source: Val, owned: bool, hint_ty: TypeId) anyerror!Val {
    const hinted = hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .cow_ty;
    const src_ty = self.tctx.derefAll(source.ty);
    const bytes = try self.coerceToByteSlice(source);
    const src_tag = self.tctx.types.items(.tag)[src_ty];
    if (owned and src_tag != .string_ty and src_tag != .vec_ty) return error.UnsupportedConstruct;
    const elem = if (src_tag == .string_ty or src_ty == typeck.TY_STR) typeck.TY_STR else self.tctx.sliceElemType(bytes.ty) orelse typeck.TY_U8;
    const cow_ty = if (hinted) hint_ty else try self.tctx.internCow(self.gpa, elem);
    const slot = try self.emitEntryAlloca(32, 8);
    try self.b.store64(slot, try self.b.constU64(@intFromBool(owned)), 0);
    try self.b.store64(slot, bytes.val, 8);
    try self.b.store64(slot, bytes.len, 16);
    try self.b.store64(slot, if (owned) try self.b.load64(source.val, 16) else try self.b.constU64(0), 24);
    return .{ .kind = .agg_ptr, .ty = cow_ty, .val = slot };
}

pub fn cowOwnedType(self: *FnLowerer, ty: TypeId) !TypeId {
    const elem = self.tctx.types.items(.a)[ty];
    if (elem == typeck.TY_STR) return self.tctx.internString(self.gpa);
    return self.tctx.internVec(self.gpa, elem);
}

pub fn cowOwned(self: *FnLowerer, recv: Val, ty: TypeId, mutable: bool) !Val {
    const owned_ty = try self.cowOwnedType(ty);
    const payload = try self.b.gep(recv.val, try self.b.constU64(8), 1);
    const copy = try self.b.createBlock();
    const ready = try self.b.createBlock();
    try self.b.branch(try self.b.cmp(.cmp_eq, try self.b.load64(recv.val, 0), try self.b.constU64(0)), copy, ready);
    self.b.switchToBlock(copy);
    try self.b.sealBlock(copy);
    const owned = try self.copyBuffer(owned_ty, recv);
    try self.emitCopyBytes(payload, owned.val, 24);
    try self.b.store64(recv.val, try self.b.constU64(1), 0);
    try self.b.jump(ready);
    self.b.switchToBlock(ready);
    try self.b.sealBlock(ready);
    if (mutable) return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, owned_ty, true), .val = payload };
    return .{ .kind = .agg_ptr, .ty = owned_ty, .val = payload };
}

pub fn referenceValue(self: *FnLowerer, v: Val, is_mut: bool) !Val {
    const ptr = if (v.kind == .agg_ptr) v.val else blk: {
        const layout = self.tctx.layoutOf(v.ty);
        const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        try self.emitStoreTyped(slot, 0, v.ty, v);
        break :blk slot;
    };
    return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, v.ty, is_mut), .val = ptr };
}

pub fn borrowBuffer(self: *FnLowerer, ty: TypeId, ptr: ValueId, hint_ty: TypeId, is_mut: bool) !?Val {
    if (self.tctx.sliceElemType(hint_ty) == null or ty >= self.tctx.types.len) return null;
    const tag = self.tctx.types.items(.tag)[ty];
    if (tag != .array and tag != .vec_ty) return null;
    var view = try self.coerceToByteSlice(.{ .kind = .agg_ptr, .ty = ty, .val = ptr });
    if (is_mut) view.ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, self.bufferElem(ty)), true);
    return view;
}

fn arrayEachRef(self: *FnLowerer, recv: Val, array: TypeId, mutable: bool) !Val {
    const elem = self.tctx.types.items(.a)[array];
    const n = self.tctx.types.items(.b)[array];
    const reference = try self.tctx.internRef(self.gpa, elem, mutable);
    const ty = try self.tctx.internArray(self.gpa, reference, n);
    const slot = try self.emitEntryAlloca(@max(self.tctx.layoutOf(ty).size, 8), 8);
    if (n != 0) {
        const src = try self.loadThroughRefs(recv);
        const index = self.allocVarId();
        const body = try self.b.createBlock();
        const done = try self.b.createBlock();
        try self.b.writeVar(index, self.b.current_block, try self.b.constU64(0));
        try self.b.jump(body);
        self.b.switchToBlock(body);
        const i = try self.b.readVar(index, body);
        const ptr = try self.b.gep(src.val, i, @max(self.tctx.layoutOf(elem).size, 1));
        try self.b.store64(try self.b.gep(slot, i, 8), ptr, 0);
        const next = try self.b.add(i, try self.b.constU64(1));
        try self.b.writeVar(index, body, next);
        try self.b.branch(try self.b.cmp(.cmp_ult, next, try self.b.constU64(n)), body, done);
        try self.b.sealBlock(body);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
    }
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn mutableSliceRef(self: *FnLowerer, ty: TypeId) !TypeId {
    // The canonical &[u8] is a primitive, so derefType cannot recover [u8].
    const inner = if (ty == typeck.TY_SLICE_U8)
        try self.tctx.internSlice(self.gpa, typeck.TY_U8)
    else
        self.tctx.derefType(ty);
    return self.tctx.internRef(self.gpa, inner, true);
}

pub fn coerceToByteSlice(self: *FnLowerer, v: Val) !Val {
    if (v.kind == .slice) return v;
    if (self.isDeque(v.ty)) return error.UnsupportedConstruct;
    const dty = self.tctx.derefAll(v.ty);
    if (dty < self.tctx.types.len) {
        const tag = self.tctx.types.items(.tag)[dty];
        if (tag == .cow_ty) {
            const elem = self.tctx.types.items(.a)[dty];
            const ty = if (elem == typeck.TY_STR)
                try self.tctx.internRef(self.gpa, typeck.TY_STR, false)
            else
                try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false);
            return .{
                .kind = .slice,
                .ty = ty,
                .val = try self.b.load64(v.val, 8),
                .len = try self.b.load64(v.val, 16),
            };
        }
        if (tag == .vec_ty or tag == .array or tag == .string_ty) {
            const elem = self.bufferElem(dty);
            const ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false);
            return .{
                .kind = .slice,
                .ty = ty,
                .val = if (tag == .array) v.val else try self.b.load64(v.val, 0),
                .len = if (tag == .array) try self.b.constU64(self.tctx.types.items(.b)[dty]) else try self.b.load64(v.val, 8),
            };
        }
    }
    return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try self.toScalar(v), .len = try self.b.constU64(0) };
}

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

pub fn orderedKey(self: *FnLowerer, key: Val) !Val {
    var v = try self.loadThroughRefs(key);
    if (v.kind == .agg_ptr) switch (self.tctx.types.items(.tag)[v.ty]) {
        .struct_ty, .tuple, .option_ty, .result_ty => return v,
        .enum_ty => return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(v.val, 0) },
        .string_ty => v = if (v.ty == try self.pathBufType()) try self.borrowedPath(v) else try self.coerceToByteSlice(v),
        .vec_ty, .array, .cow_ty => v = try self.coerceToByteSlice(v),
        else => return error.UnsupportedConstruct,
    };
    return v;
}

pub const KeyOrder = struct { less: ValueId, equal: ValueId };

pub fn selectExtremum(self: *FnLowerer, lhs: Val, rhs: Val, minimum: bool) anyerror!Val {
    const less = try self.emitGenericLt(rhs, lhs);
    const a = if (minimum) rhs else lhs;
    const b = if (minimum) lhs else rhs;
    var result = lhs;
    result.val = try self.b.select(.u64, less, a.val, b.val);
    if (lhs.kind == .slice or lhs.kind == .int128)
        result.len = try self.b.select(.u64, less, a.len, b.len);
    return result;
}

pub fn emitGenericLt(self: *FnLowerer, lv: Val, rv: Val) anyerror!ValueId {
    return (try self.compareKeys(lv, rv)).less;
}

pub fn orderingCode(name: []const u8) ?u64 {
    if (std.mem.eql(u8, name, "Less")) return std.math.maxInt(u64);
    if (std.mem.eql(u8, name, "Equal")) return 0;
    if (std.mem.eql(u8, name, "Greater")) return 1;
    return null;
}

pub fn orderingValue(self: *FnLowerer, order: KeyOrder) !Val {
    const b = &self.b;
    const non_less = try b.select(.u64, order.equal, try b.constU64(0), try b.constU64(1));
    return .{ .kind = .scalar, .ty = typeck.TY_ORDERING, .val = try b.select(.u64, order.less, try b.constU64(std.math.maxInt(u64)), non_less) };
}

pub fn compareValues(self: *FnLowerer, lhs: Val, rhs: Val, partial: bool) anyerror!Val {
    const order = try self.compareKeys(lhs, rhs);
    const b = &self.b;
    const result = try self.orderingValue(order);
    if (!partial) return result;
    // Nested NaNs can make all three relations false.
    const greater = try self.emitGenericLt(rhs, lhs);
    const option = try self.emitOptionSome(result, typeck.TY_ERROR);
    try b.store64(option.val, try b.bitOr(try b.bitOr(order.less, order.equal), greater), 0);
    return option;
}

// Carry equality alongside less-than so nested keys are traversed only once.
pub fn compareKeys(self: *FnLowerer, lhs: Val, rhs: Val) anyerror!KeyOrder {
    return self.compareKeyFields(lhs, rhs, 0);
}

pub fn compareKeyFields(self: *FnLowerer, lhs: Val, rhs: Val, depth: u8) anyerror!KeyOrder {
    if (depth == 64) return error.UnsupportedConstruct;
    const x = try self.orderedKey(lhs);
    const y = try self.orderedKey(rhs);
    if (self.tctx.isPathRef(x.ty) and self.tctx.isPathRef(y.ty))
        return self.comparePaths(x, y, depth);
    const b = &self.b;
    if (x.kind != y.kind) return error.UnsupportedConstruct;
    if (x.kind == .agg_ptr) {
        const tag = self.tctx.types.items(.tag)[x.ty];
        const y_tag = self.tctx.types.items(.tag)[y.ty];
        if (x.ty != y.ty and !((tag == .option_ty or tag == .result_ty) and y_tag == tag)) return error.UnsupportedConstruct;
        const finished = try b.createBlock();
        const field_less = self.allocVarId();
        const field_equal = self.allocVarId();
        if (tag == .option_ty or tag == .result_ty) {
            // None < Some and Ok < Err follow discriminant order. Only
            // inspect a payload when both operands have that variant.
            const left = try b.load64(x.val, 0);
            const right = try b.load64(y.val, 0);
            const same = try b.cmp(.cmp_eq, left, right);
            try b.writeVar(field_less, b.current_block, try b.cmp(.cmp_ult, left, right));
            try b.writeVar(field_equal, b.current_block, same);
            const count: usize = if (tag == .option_ty) 1 else 2;
            for (0..count) |i| {
                const x_ty = if (i == 0) self.tctx.types.items(.a)[x.ty] else self.tctx.types.items(.b)[x.ty];
                const y_ty = if (i == 0) self.tctx.types.items(.a)[y.ty] else self.tctx.types.items(.b)[y.ty];
                if (x_ty == typeck.TY_VOID and y_ty == typeck.TY_VOID) continue;
                if (x_ty == typeck.TY_VOID or y_ty == typeck.TY_VOID) return error.UnsupportedConstruct;
                const discr = try b.constU64(if (tag == .option_ty) 1 else i);
                const active = try b.createBlock();
                const next = try b.createBlock();
                try b.branch(try b.bitAnd(same, try b.cmp(.cmp_eq, left, discr)), active, next);
                b.switchToBlock(active);
                try b.sealBlock(active);
                const a = try self.emitLoadTyped(x.val, 8, x_ty);
                const d = try self.emitLoadTyped(y.val, 8, y_ty);
                const part = try self.compareKeyFields(a, d, depth + 1);
                try b.writeVar(field_less, b.current_block, part.less);
                try b.writeVar(field_equal, b.current_block, part.equal);
                try b.jump(finished);
                b.switchToBlock(next);
                try b.sealBlock(next);
            }
            try b.jump(finished);
            b.switchToBlock(finished);
            try b.sealBlock(finished);
            return .{ .less = try b.readVar(field_less, finished), .equal = try b.readVar(field_equal, finished) };
        }
        var field_idx: u32 = 0;
        while (self.tctx.lookupStructFieldByIndex(x.ty, field_idx) orelse self.tupleField(x.ty, field_idx)) |field| : (field_idx += 1) {
            const lhs_field = try self.emitLoadTyped(x.val, field.offset, field.ty);
            const rhs_field = try self.emitLoadTyped(y.val, field.offset, field.ty);
            const order = try self.compareKeyFields(lhs_field, rhs_field, depth + 1);
            try b.writeVar(field_less, b.current_block, order.less);
            try b.writeVar(field_equal, b.current_block, order.equal);
            const next = try b.createBlock();
            try b.branch(order.equal, next, finished);
            b.switchToBlock(next);
            try b.sealBlock(next);
        }
        try b.writeVar(field_less, b.current_block, try b.constU64(0));
        try b.writeVar(field_equal, b.current_block, try b.constU64(1));
        try b.jump(finished);
        b.switchToBlock(finished);
        try b.sealBlock(finished);
        return .{ .less = try b.readVar(field_less, finished), .equal = try b.readVar(field_equal, finished) };
    }
    if (x.kind == .int128) return .{
        .less = (try self.wideBinary(.lt, x, y)).val,
        .equal = (try self.wideBinary(.eq_eq, x, y)).val,
    };
    if (x.kind == .scalar) {
        if (self.tctx.isFloat(x.ty)) return .{
            .less = try b.cmp(.fcmp_lt, x.val, y.val),
            .equal = try b.cmp(.fcmp_eq, x.val, y.val),
        };
        // Unsuffixed integer bounds can still carry the u64 default.
        // Range containment reverses the operands at the upper bound,
        // so either operand must supply the signed ordering.
        const signed = self.tctx.isSigned(x.ty) or self.tctx.isSigned(y.ty);
        const a = if (signed) try self.signExtendFromType(x.val, x.ty) else x.val;
        const d = if (signed) try self.signExtendFromType(y.val, y.ty) else y.val;
        return .{ .less = try b.cmp(if (signed) .cmp_lt else .cmp_ult, a, d), .equal = try b.cmp(.cmp_eq, a, d) };
    }
    if (x.kind != .slice) return error.UnsupportedConstruct;

    // The first unequal element decides order. Equal prefixes compare by length.
    const index = try self.iteratorCounter();
    const less = self.allocVarId();
    const equal = self.allocVarId();
    const header = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(header);
    b.switchToBlock(header);
    const i = try b.readVar(index, header);
    try b.writeVar(less, header, try b.cmp(.cmp_ult, x.len, y.len));
    try b.writeVar(equal, header, try b.cmp(.cmp_eq, x.len, y.len));
    try b.branch(try b.bitAnd(try b.cmp(.cmp_ult, i, x.len), try b.cmp(.cmp_ult, i, y.len)), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const elem = self.tctx.sliceElemType(x.ty) orelse typeck.TY_U8;
    if (elem != (self.tctx.sliceElemType(y.ty) orelse typeck.TY_U8)) return error.UnsupportedConstruct;
    const stride = @max(1, self.tctx.layoutOf(elem).size);
    const a = try self.emitLoadTyped(try b.gep(x.val, i, stride), 0, elem);
    const d = try self.emitLoadTyped(try b.gep(y.val, i, stride), 0, elem);
    const part = try self.compareKeyFields(a, d, depth + 1);
    try b.writeVar(less, b.current_block, part.less);
    try b.writeVar(equal, b.current_block, part.equal);
    try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
    try b.branch(part.equal, header, done);
    try b.sealBlock(header);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .less = try b.readVar(less, done), .equal = try b.readVar(equal, done) };
}

pub const Compaction = union(enum) {
    retain: struct { predicate: NodeIndex, mutable: bool },
    dedup: SequenceComparison,
};

pub fn compactSequence(self: *FnLowerer, seq: Val, elem: TypeId, vec: ?ValueId, operation: Compaction) anyerror!Val {
    const b = &self.b;
    const layout = self.tctx.layoutOf(elem);
    const stride = @max(1, layout.size);
    const one = try b.constU64(1);
    const first = if (operation == .retain)
        try b.constU64(0)
    else
        try b.select(.u64, try b.cmp(.cmp_ult, seq.len, one), seq.len, one);
    const read = self.allocVarId();
    const kept = self.allocVarId();
    const header = try b.createBlock();
    const check = try b.createBlock();
    const keep = try b.createBlock();
    const next = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(read, b.current_block, first);
    try b.writeVar(kept, b.current_block, first);
    try b.jump(header);
    b.switchToBlock(header);
    const i = try b.readVar(read, header);
    const n = try b.readVar(kept, header);
    try b.branch(try b.cmp(.cmp_ult, i, seq.len), check, done);
    b.switchToBlock(check);
    try b.sealBlock(check);
    const deque = self.isDeque(seq.ty);
    const elem_src = if (deque) try self.dequePtr(seq, i) else try b.gep(seq.val, i, stride);
    const discard = if (vec != null and self.mayNeedDrop(elem)) try b.createBlock() else next;
    if (operation == .retain) {
        const filter = operation.retain;
        const result = if (self.tctx.types.items(.tag)[seq.ty] == .map_ty) blk: {
            const key = self.tctx.types.items(.a)[seq.ty];
            const value = self.tctx.types.items(.b)[seq.ty];
            const field = self.tupleField(elem, 1) orelse return error.UnsupportedConstruct;
            const ptr = try b.gep(elem_src, try b.constU64(field.offset), 1);
            break :blk try self.invokeInlineCallableArgs(filter.predicate, &.{
                .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, key, false), .val = elem_src },
                .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, value, true), .val = ptr },
            }, typeck.TY_BOOL);
        } else try self.invokeInlineCallable(filter.predicate, .{
            .kind = .scalar,
            .ty = try self.tctx.internRef(self.gpa, elem, filter.mutable),
            .val = elem_src,
        }, typeck.TY_BOOL);
        if (result.ty != typeck.TY_BOOL) return error.UnsupportedConstruct;
        try b.branch(try self.toScalar(result), keep, discard);
    } else {
        const comparison = operation.dedup;
        const prev = try b.gep(seq.val, try b.sub(n, one), stride);
        const ref = try self.tctx.internRef(self.gpa, elem, true);
        const current = Val{ .kind = .scalar, .ty = ref, .val = elem_src };
        const previous = Val{ .kind = .scalar, .ty = ref, .val = prev };
        const equal = switch (comparison) {
            .natural => try self.emitGenericEq(try self.emitLoadTyped(elem_src, 0, elem), try self.emitLoadTyped(prev, 0, elem)),
            .key => |f| blk: {
                const a = try self.invokeInlineCallable(f, current, typeck.TY_ERROR);
                const b_key = try self.invokeInlineCallable(f, previous, typeck.TY_ERROR);
                break :blk try self.emitGenericEq(a, b_key);
            },
            .comparator => |f| blk: {
                const result = try self.invokeInlineCallableArgs(f, &.{ current, previous }, typeck.TY_BOOL);
                if (result.ty != typeck.TY_BOOL) return error.UnsupportedConstruct;
                break :blk try self.toScalar(result);
            },
        };
        try b.branch(equal, discard, keep);
    }
    if (discard != next) {
        b.switchToBlock(discard);
        try b.sealBlock(discard);
        try self.visitField(null, elem_src, 0, elem);
        try b.jump(next);
    }
    b.switchToBlock(keep);
    try b.sealBlock(keep);
    const move = try b.createBlock();
    const advance = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, i, n), advance, move);
    b.switchToBlock(move);
    try b.sealBlock(move);
    const dst = if (deque) try self.dequePtr(seq, n) else try b.gep(seq.val, n, stride);
    // Fixed storage still owns the suffix, so move displaced values there.
    if (vec == null) {
        const tmp = try self.emitEntryAlloca(stride, layout.@"align");
        try self.emitCopyBytes(tmp, dst, layout.size);
        try self.emitCopyBytes(dst, elem_src, layout.size);
        try self.emitCopyBytes(elem_src, tmp, layout.size);
    } else {
        try self.emitCopyBytes(dst, elem_src, layout.size);
    }
    try b.jump(advance);
    b.switchToBlock(advance);
    try b.sealBlock(advance);
    try b.writeVar(kept, advance, try b.add(n, one));
    try b.jump(next);
    b.switchToBlock(next);
    try b.sealBlock(next);
    try b.writeVar(read, next, try b.add(i, one));
    try b.jump(header);
    try b.sealBlock(header);
    b.switchToBlock(done);
    try b.sealBlock(done);
    if (vec) |ptr| {
        try b.store64(ptr, n, 8);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    return .{ .kind = .slice, .ty = seq.ty, .val = seq.val, .len = n };
}

pub const SequenceComparison = union(enum) { natural, key: NodeIndex, comparator: NodeIndex };

fn emitCompareLess(self: *FnLowerer, a_ptr: ValueId, b_ptr: ValueId, elem: TypeId, ref: TypeId, order: SequenceComparison) anyerror!ValueId {
    const b = &self.b;
    const a_ref = Val{ .kind = .scalar, .ty = ref, .val = a_ptr };
    const b_ref = Val{ .kind = .scalar, .ty = ref, .val = b_ptr };
    return switch (order) {
        .natural => try self.emitGenericLt(try self.emitLoadTyped(a_ptr, 0, elem), try self.emitLoadTyped(b_ptr, 0, elem)),
        .key => |f| try self.emitGenericLt(
            try self.invokeInlineCallable(f, a_ref, typeck.TY_ERROR),
            try self.invokeInlineCallable(f, b_ref, typeck.TY_ERROR),
        ),
        .comparator => |f| blk: {
            const result = try self.invokeInlineCallableArgs(f, &.{ a_ref, b_ref }, typeck.TY_ORDERING);
            if (result.ty != typeck.TY_ORDERING) return error.UnsupportedConstruct;
            break :blk try b.cmp(.cmp_lt, try self.toScalar(result), try b.constU64(0));
        },
    };
}

fn emitSwapBytes(self: *FnLowerer, a_ptr: ValueId, b_ptr: ValueId, tmp: ValueId, stride: u32) anyerror!void {
    try self.emitCopyBytes(tmp, a_ptr, stride);
    try self.emitCopyBytes(a_ptr, b_ptr, stride);
    try self.emitCopyBytes(b_ptr, tmp, stride);
}

// Build from the last parent down, then extract maxima into the sorted suffix.
// Both phases share one sift loop and one element-sized scratch slot.
fn emitHeapSort(self: *FnLowerer, seq: Val, elem: TypeId, ref: TypeId, order: SequenceComparison, tmp: ValueId, stride: u32, done: @TypeOf(self.b.current_block)) anyerror!void {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const two = try b.constU64(2);
    const phase = try b.createBlock();
    const build = try b.createBlock();
    const check_end = try b.createBlock();
    const extract = try b.createBlock();
    const sift = try b.createBlock();
    const children = try b.createBlock();
    const siblings = try b.createBlock();
    const compare = try b.createBlock();
    const swap = try b.createBlock();
    const start_var = self.allocVarId();
    const end_var = self.allocVarId();
    const root_var = self.allocVarId();
    const child_var = self.allocVarId();
    try b.writeVar(start_var, b.current_block, try b.udiv(seq.len, two));
    try b.writeVar(end_var, b.current_block, seq.len);
    try b.jump(phase);

    b.switchToBlock(phase);
    const start = try b.readVar(start_var, phase);
    const end = try b.readVar(end_var, phase);
    try b.branch(try b.cmp(.cmp_eq, start, zero), check_end, build);

    b.switchToBlock(build);
    try b.sealBlock(build);
    const parent = try b.sub(start, one);
    try b.writeVar(start_var, build, parent);
    try b.writeVar(root_var, build, parent);
    try b.jump(sift);

    b.switchToBlock(check_end);
    try b.sealBlock(check_end);
    try b.branch(try b.cmp(.cmp_ult, one, end), extract, done);
    b.switchToBlock(extract);
    try b.sealBlock(extract);
    const last = try b.sub(end, one);
    try emitSwapBytes(self, seq.val, try b.gep(seq.val, last, stride), tmp, stride);
    try b.writeVar(end_var, b.current_block, last);
    try b.writeVar(root_var, b.current_block, zero);
    try b.jump(sift);

    b.switchToBlock(sift);
    const parent_index = try b.readVar(root_var, sift);
    const size = try b.readVar(end_var, sift);
    try b.branch(try b.cmp(.cmp_ult, parent_index, try b.udiv(size, two)), children, phase);

    b.switchToBlock(children);
    try b.sealBlock(children);
    const left = try b.add(try b.add(parent_index, parent_index), one);
    const right = try b.add(left, one);
    try b.writeVar(child_var, children, left);
    try b.branch(try b.cmp(.cmp_ult, right, size), siblings, compare);

    b.switchToBlock(siblings);
    try b.sealBlock(siblings);
    const left_ptr = try b.gep(seq.val, left, stride);
    const right_ptr = try b.gep(seq.val, right, stride);
    const larger = try emitCompareLess(self, left_ptr, right_ptr, elem, ref, order);
    try b.writeVar(child_var, b.current_block, try b.select(.u64, larger, right, left));
    try b.jump(compare);

    b.switchToBlock(compare);
    try b.sealBlock(compare);
    const child = try b.readVar(child_var, compare);
    const root_ptr = try b.gep(seq.val, parent_index, stride);
    const child_ptr = try b.gep(seq.val, child, stride);
    try b.branch(try emitCompareLess(self, root_ptr, child_ptr, elem, ref, order), swap, phase);

    b.switchToBlock(swap);
    try b.sealBlock(swap);
    try emitSwapBytes(self, root_ptr, child_ptr, tmp, stride);
    try b.writeVar(root_var, b.current_block, child);
    try b.jump(sift);
    try b.sealBlock(sift);
    try b.sealBlock(phase);
}

// Keep the exported lowering entry point. Heapsort can reorder equal keys.
pub fn insertionSort(self: *FnLowerer, seq: Val, elem: TypeId, order: SequenceComparison) anyerror!Val {
    const b = &self.b;
    const layout = self.tctx.layoutOf(elem);
    if (layout.size == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    const stride = layout.size;
    const tmp = try self.emitEntryAlloca(stride, layout.@"align");
    const ref = try self.tctx.internRef(self.gpa, elem, false);
    const one = try b.constU64(1);
    const outer = try b.createBlock();
    const start = try b.createBlock();
    const inner = try b.createBlock();
    const check = try b.createBlock();
    const swap = try b.createBlock();
    const next = try b.createBlock();
    const done = try b.createBlock();
    const small = try b.createBlock();
    const heap = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, seq.len, try b.constU64(17)), small, heap);
    b.switchToBlock(heap);
    try b.sealBlock(heap);
    try emitHeapSort(self, seq, elem, ref, order, tmp, stride, done);

    b.switchToBlock(small);
    try b.sealBlock(small);
    const index = self.allocVarId();
    const cursor = self.allocVarId();
    try b.writeVar(index, b.current_block, one);
    try b.jump(outer);
    b.switchToBlock(outer);
    const i = try b.readVar(index, outer);
    try b.branch(try b.cmp(.cmp_ult, i, seq.len), start, done);
    b.switchToBlock(start);
    try b.sealBlock(start);
    try b.writeVar(cursor, start, i);
    try b.jump(inner);
    b.switchToBlock(inner);
    const j = try b.readVar(cursor, inner);
    try b.branch(try b.cmp(.cmp_eq, j, try b.constU64(0)), next, check);
    b.switchToBlock(check);
    try b.sealBlock(check);
    const prev = try b.sub(j, one);
    const cur_ptr = try b.gep(seq.val, j, stride);
    const prev_ptr = try b.gep(seq.val, prev, stride);
    try b.branch(try emitCompareLess(self, cur_ptr, prev_ptr, elem, ref, order), swap, next);
    b.switchToBlock(swap);
    try b.sealBlock(swap);
    try emitSwapBytes(self, cur_ptr, prev_ptr, tmp, stride);
    try b.writeVar(cursor, b.current_block, prev);
    try b.jump(inner);
    try b.sealBlock(inner);
    b.switchToBlock(next);
    try b.sealBlock(next);
    try b.writeVar(index, next, try b.add(i, one));
    try b.jump(outer);
    try b.sealBlock(outer);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub const Search = enum {
    binary_search,
    binary_search_by,
    binary_search_by_key,
    partition_point,

    pub fn parse(name: []const u8, argc: usize) ?Search {
        const op = std.meta.stringToEnum(Search, name) orelse return null;
        const arity: usize = if (op == .binary_search_by_key) 2 else 1;
        return if (argc == arity) op else null;
    }
};

pub fn searchSorted(self: *FnLowerer, seq: Val, elem: TypeId, op: Search, args: []const NodeIndex) anyerror!Val {
    const b = &self.b;
    const target = switch (op) {
        .binary_search, .binary_search_by_key => try self.lowerExpr(args[0]),
        .binary_search_by, .partition_point => null,
    };
    const low = try self.iteratorCounter();
    const high = self.allocVarId();
    try b.writeVar(high, b.current_block, seq.len);
    const slot = if (op != .partition_point) try self.emitEntryAlloca(16, 8) else null;
    const one = try b.constU64(1);
    const zero = try b.constU64(0);
    if (slot) |ptr| try b.store64(ptr, one, 0);
    const header = try b.createBlock();
    const check = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(header);
    b.switchToBlock(header);
    const lo = try b.readVar(low, header);
    const hi = try b.readVar(high, header);
    try b.branch(try b.cmp(.cmp_ult, lo, hi), check, done);
    b.switchToBlock(check);
    try b.sealBlock(check);
    const mid = try b.add(lo, try b.lsr(try b.sub(hi, lo), one));
    const probe = Val{
        .kind = .scalar,
        .ty = try self.tctx.internRef(self.gpa, elem, false),
        .val = try b.gep(seq.val, mid, @max(1, self.tctx.layoutOf(elem).size)),
    };
    const order: KeyOrder = switch (op) {
        .binary_search => try self.compareKeys(probe, target.?),
        .binary_search_by_key => try self.compareKeys(try self.invokeInlineCallable(args[1], probe, typeck.TY_ERROR), target.?),
        .binary_search_by => blk: {
            const cmp = try self.invokeInlineCallable(args[0], probe, typeck.TY_ORDERING);
            if (cmp.ty != typeck.TY_ORDERING) return error.UnsupportedConstruct;
            const value = try self.toScalar(cmp);
            break :blk .{ .less = try b.cmp(.cmp_lt, value, zero), .equal = try b.cmp(.cmp_eq, value, zero) };
        },
        .partition_point => blk: {
            const pred = try self.invokeInlineCallable(args[0], probe, typeck.TY_BOOL);
            if (pred.ty != typeck.TY_BOOL) return error.UnsupportedConstruct;
            break :blk .{ .less = try self.toScalar(pred), .equal = zero };
        },
    };
    // Equality collapses [lo, hi) to [mid, mid), preserving the hit index.
    var next_lo = try b.select(.u64, order.less, try b.add(mid, one), lo);
    if (slot) |ptr| {
        next_lo = try b.select(.u64, order.equal, mid, next_lo);
        try b.store64(ptr, try b.select(.u64, order.equal, zero, one), 0);
    }
    try b.writeVar(low, b.current_block, next_lo);
    try b.writeVar(high, b.current_block, try b.select(.u64, order.less, hi, mid));
    try b.jump(header);
    try b.sealBlock(header);
    b.switchToBlock(done);
    try b.sealBlock(done);
    const result = slot orelse return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = lo };
    try b.store64(result, lo, 8);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, typeck.TY_USIZE), .val = result };
}

// Both float types use binary64 registers. Only f32 memory has a
// different layout. Rebase normal exponents and scale subnormals exactly.
pub fn expandF32(self: *FnLowerer, bits: ValueId) !ValueId {
    const b = &self.b;
    const mag = try b.bitAnd(bits, try b.constU64(0x7fff_ffff));
    const sign = try b.shl(try b.bitAnd(bits, try b.constU64(0x8000_0000)), try b.constU64(32));
    const bias = try b.select(.u64, try b.cmp(.cmp_ult, mag, try b.constU64(0x7f80_0000)), try b.constU64(896 << 52), try b.constU64(1792 << 52));
    const normal = try b.add(try b.shl(mag, try b.constU64(29)), bias);
    const tiny = try b.fmul(try b.u64ToF64(mag), try b.constU64(@bitCast(@as(f64, 0x1p-149))));
    return b.bitOr(sign, try b.select(.u64, try b.cmp(.cmp_ult, mag, try b.constU64(1 << 23)), tiny, normal));
}

pub fn packF32(self: *FnLowerer, bits: ValueId) !ValueId {
    const b = &self.b;
    const mag = try b.bitAnd(bits, try b.constU64(0x7fff_ffff_ffff_ffff));
    const sign = try b.bitAnd(try b.lsr(bits, try b.constU64(32)), try b.constU64(0x8000_0000));
    // Round the discarded 29 bits to nearest, ties to even.
    const shift = try b.constU64(29);
    const odd = try b.bitAnd(try b.lsr(mag, shift), try b.constU64(1));
    const rounded = try b.add(mag, try b.add(odd, try b.constU64((1 << 28) - 1)));
    const normal = try b.lsr(try b.sub(rounded, try b.constU64(896 << 52)), shift);
    // Adding 2^-97 places the low bit of the sum at 2^-149.
    const bias = try b.constU64(@bitCast(@as(f64, 0x1p-97)));
    const tiny = try b.sub(try b.fadd(mag, bias), bias);
    const finite = try b.select(.u64, try b.cmp(.cmp_ult, mag, try b.constU64(897 << 52)), tiny, normal);
    // Invert expandF32's payload shift. A NaN with only discarded bits must stay a NaN.
    const fraction = try b.bitAnd(mag, try b.constU64(0x000f_ffff_ffff_ffff));
    const payload = try b.lsr(fraction, shift);
    const nan = try b.bitOr(try b.constU64(0x7f80_0000), try b.select(.u64, try b.cmp(.cmp_eq, payload, try b.constU64(0)), try b.constU64(0x0040_0000), payload));
    const special = try b.select(.u64, try b.cmp(.cmp_ult, try b.constU64(0x7ff0_0000_0000_0000), mag), nan, try b.constU64(0x7f80_0000));
    return b.bitOr(sign, try b.select(.u64, try b.cmp(.cmp_ult, mag, try b.constU64(1151 << 52)), finite, special));
}

pub fn floatExtrema(self: *FnLowerer, x: ValueId, y: ValueId, minimum: bool) !ValueId {
    const b = &self.b;
    const take_x = if (minimum) try b.cmp(.fcmp_lt, x, y) else try b.cmp(.fcmp_lt, y, x);
    const ordered = try b.select(.u64, take_x, x, y);
    const other = try b.select(.u64, try b.cmp(.fcmp_ne, x, x), y, ordered);
    return b.select(.u64, try b.cmp(.fcmp_ne, y, y), x, other);
}

pub const FpCategory = enum(u8) { Nan, Infinite, Zero, Subnormal, Normal };

pub fn floatBitsType(ty: TypeId) TypeId {
    return if (ty == typeck.TY_F32) typeck.TY_U32 else typeck.TY_U64;
}

pub fn floatQueryType(ty: TypeId, name: []const u8) ?TypeId {
    if (ty != typeck.TY_F32 and ty != typeck.TY_F64) return null;
    return switch (std.meta.stringToEnum(FloatMethod, name) orelse return null) {
        .classify => typeck.TY_FP_CATEGORY,
        .to_bits => floatBitsType(ty),
        .is_nan, .is_finite, .is_infinite, .is_normal, .is_subnormal => typeck.TY_BOOL,
        .abs, .sqrt, .exp, .min, .max, .clamp, .floor, .ceil, .round => null,
    };
}

pub const FloatMethod = enum { classify, to_bits, is_infinite, is_normal, is_subnormal, is_finite, is_nan, abs, sqrt, exp, min, max, clamp, floor, ceil, round };

pub fn floatMethod(self: *FnLowerer, recv: Val, ty: TypeId, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const op = std.meta.stringToEnum(FloatMethod, name) orelse return null;
    const arity: usize = switch (op) {
        .min, .max => 1,
        .clamp => 2,
        .classify, .to_bits, .is_infinite, .is_normal, .is_subnormal, .is_finite, .is_nan, .abs, .sqrt, .exp, .floor, .ceil, .round => 0,
    };
    if (args.len != arity) return null;
    var value = recv;
    while (value.ty != ty) value = try self.emitLoadTyped(value.val, 0, self.tctx.derefType(value.ty));
    const x = value.val;
    const b = &self.b;
    const result = switch (op) {
        .to_bits, .classify, .is_nan, .is_infinite, .is_finite, .is_normal, .is_subnormal => {
            // Signless IEEE encodings increase from zero through infinity, then NaNs.
            const single = ty == typeck.TY_F32;
            const bits = if (single) try self.packF32(x) else x;
            if (op == .to_bits) return Val{ .kind = .scalar, .ty = floatBitsType(ty), .val = bits };
            const mag = try b.bitAnd(bits, try b.constU64(if (single) 0x7fff_ffff else 0x7fff_ffff_ffff_ffff));
            const inf = try b.constU64(if (single) 0x7f80_0000 else 0x7ff0_0000_0000_0000);
            const min_normal = try b.constU64(if (single) 1 << 23 else 1 << 52);
            const answer = switch (op) {
                .is_nan => try b.cmp(.cmp_ult, inf, mag),
                .is_infinite => try b.cmp(.cmp_eq, mag, inf),
                .is_finite => try b.cmp(.cmp_ult, mag, inf),
                .is_normal => try b.bitAnd(try b.cmp(.cmp_ule, min_normal, mag), try b.cmp(.cmp_ult, mag, inf)),
                .is_subnormal => try b.bitAnd(try b.cmp(.cmp_ne, mag, try b.constU64(0)), try b.cmp(.cmp_ult, mag, min_normal)),
                .classify => blk: {
                    const tiny = try b.select(.u64, try b.cmp(.cmp_eq, mag, try b.constU64(0)), try b.constU64(@backingInt(FpCategory.Zero)), try b.constU64(@backingInt(FpCategory.Subnormal)));
                    const finite = try b.select(.u64, try b.cmp(.cmp_ult, mag, min_normal), tiny, try b.constU64(@backingInt(FpCategory.Normal)));
                    const special = try b.select(.u64, try b.cmp(.cmp_eq, mag, inf), try b.constU64(@backingInt(FpCategory.Infinite)), try b.constU64(@backingInt(FpCategory.Nan)));
                    break :blk try b.select(.u64, try b.cmp(.cmp_ult, mag, inf), finite, special);
                },
                else => unreachable,
            };
            return Val{ .kind = .scalar, .ty = if (op == .classify) typeck.TY_FP_CATEGORY else typeck.TY_BOOL, .val = answer };
        },
        .abs => try b.bitAnd(x, try b.constU64(0x7fff_ffff_ffff_ffff)),
        .sqrt, .exp => blk: {
            const result_value = if (op == .sqrt) try b.fsqrt(x) else try b.call(try self.helper(.f64_exp), .u64, &.{x});
            break :blk if (ty == typeck.TY_F32) try self.expandF32(try self.packF32(result_value)) else result_value;
        },
        .min, .max, .clamp => blk: {
            const y = try self.lowerExprWithHint(args[0], ty);
            const best = try self.floatExtrema(x, y.val, op == .min);
            if (op != .clamp) break :blk best;
            const hi = try self.lowerExprWithHint(args[1], ty);
            break :blk try self.floatExtrema(best, hi.val, true);
        },
        .floor, .ceil, .round => blk: {
            const sign = try b.bitAnd(x, try b.constU64(1 << 63));
            const mag = try b.bitXor(x, sign);
            const small = try b.cmp(.cmp_ult, mag, try b.constU64(@bitCast(@as(f64, 0x1p52))));
            const zero = try b.constU64(0);
            const safe = try b.select(.u64, small, mag, zero);
            const whole = try b.i64ToF64(try b.f64ToI64(safe));
            const frac = try b.fsub(safe, whole);
            const bump = if (op == .round)
                try b.cmp(.fcmp_le, try b.constU64(@bitCast(@as(f64, 0.5))), frac)
            else
                try b.bitAnd(try b.cmp(.fcmp_lt, zero, frac), try b.cmp(if (op == .floor) .cmp_ne else .cmp_eq, sign, zero));
            const up = try b.fadd(whole, try b.constU64(@bitCast(@as(f64, 1.0))));
            const signed = try b.bitOr(sign, try b.select(.u64, bump, up, whole));
            break :blk try b.select(.u64, small, signed, x);
        },
    };
    return Val{ .kind = .scalar, .ty = ty, .val = result };
}

pub fn tryIntoArray(self: *FnLowerer, recv: Val, hint: TypeId) !Val {
    const ok = if (hint < self.tctx.types.len and self.tctx.types.items(.tag)[hint] == .result_ty)
        self.tctx.types.items(.a)[hint]
    else
        hint;
    if (ok >= self.tctx.types.len) return error.UnsupportedConstruct;
    const borrowed = switch (self.tctx.types.items(.tag)[ok]) {
        .ref_imm, .ref_mut => true,
        .array => false,
        else => return error.UnsupportedConstruct,
    };
    const ty = if (borrowed) self.tctx.types.items(.a)[ok] else ok;
    if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .array) return error.UnsupportedConstruct;
    const seq = try self.coerceToByteSlice(recv);
    const elem = self.tctx.sliceElemType(seq.ty) orelse return error.UnsupportedConstruct;
    if (elem != self.tctx.types.items(.a)[ty]) return error.UnsupportedConstruct;
    const n = self.tctx.types.items(.b)[ty];
    const owned_vec = self.tctx.types.items(.tag)[recv.ty] == .vec_ty;
    if (owned_vec and borrowed) return error.UnsupportedConstruct;
    const result_ty = try self.tctx.internResult(self.gpa, ok, if (owned_vec) recv.ty else typeck.TY_I64);
    const layout = self.tctx.layoutOf(result_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const failed = try self.b.cmp(.cmp_ne, seq.len, try self.b.constU64(n));
    try self.b.store64(slot, failed, 0);
    if (owned_vec) {
        try self.emitStoreTyped(slot, 8, recv.ty, recv);
    } else {
        try self.b.store64(slot, try self.b.constU64(1), 8);
    }

    // Guard the copy so a short slice never reads past its end.
    const copy = try self.b.createBlock();
    const done = try self.b.createBlock();
    try self.b.branch(failed, done, copy);
    self.b.switchToBlock(copy);
    try self.b.sealBlock(copy);
    if (borrowed) {
        try self.b.store64(slot, seq.val, 8);
    } else {
        const payload = try self.b.gep(slot, try self.b.constU64(8), 1);
        try self.emitCopyBytes(payload, seq.val, self.tctx.layoutOf(ty).size);
    }
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
}

pub fn scalarOption(self: *FnLowerer, ty: TypeId, value: ValueId, valid: ValueId) !Val {
    const result = try self.emitOptionNone(try self.tctx.internOption(self.gpa, ty));
    try self.b.store64(result.val, valid, 0);
    const payload = try self.b.select(.u64, valid, value, try self.b.constU64(0));
    try self.emitStoreTyped(result.val, 8, ty, .{ .kind = .scalar, .ty = ty, .val = payload });
    return result;
}

pub const CharProperty = enum(u8) {
    is_alphabetic = 1,
    is_numeric = 2,
    is_alphanumeric = 3,
    is_lowercase = 4,
    is_uppercase = 8,
    is_whitespace = 16,
};

pub fn charProperty(self: *FnLowerer, cp: ValueId, property: CharProperty) !Val {
    const table = @import("../char_properties.zig");
    if (self.out.char_tables == null) {
        self.out.char_tables = .{
            .pages = try self.out.module.addRodata(self.gpa, &table.pages),
            .data = try self.out.module.addRodata(self.gpa, &table.data),
        };
    }
    const offsets = self.out.char_tables.?;
    const b = &self.b;
    const pages = try b.strPtr(offsets.pages, table.pages.len);
    const data = try b.strPtr(offsets.data, table.data.len);
    // The high bits of a Unicode scalar index one of 0x1100 pages.
    const shift = try b.constU64(8);
    const page = try b.load8(try b.gep(pages, try b.lsr(cp, shift), 1), 0);
    const low = try b.bitAnd(cp, try b.constU64(255));
    const index = try b.bitOr(try b.shl(page, shift), low);
    const flags = try b.load8(try b.gep(data, index, 1), 0);
    const bits = try b.bitAnd(flags, try b.constU64(@backingInt(property)));
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_ne, bits, try b.constU64(0)) };
}

pub const AsciiMethod = enum {
    is_ascii,
    is_ascii_alphabetic,
    is_ascii_digit,
    is_ascii_alphanumeric,
    is_ascii_hexdigit,
    is_ascii_lowercase,
    is_ascii_uppercase,
    is_ascii_whitespace,
    is_ascii_control,
    is_control,
    is_ascii_graphic,
    is_ascii_punctuation,
    to_ascii_lowercase,
    to_ascii_uppercase,
    eq_ignore_ascii_case,
};

pub fn scalarRange(self: *FnLowerer, v: ValueId, first: u32, last: u32) !ValueId {
    // Unsigned subtraction puts values below first above the range.
    const offset = try self.b.sub(v, try self.b.constU64(first));
    return self.b.cmp(.cmp_ule, offset, try self.b.constU64(last - first));
}

pub fn asciiCase(self: *FnLowerer, v: ValueId, lower: bool) !ValueId {
    const change = if (lower) try self.scalarRange(v, 'A', 'Z') else try self.scalarRange(v, 'a', 'z');
    const flipped = try self.b.bitXor(v, try self.b.constU64(0x20));
    return self.b.select(.u64, change, flipped, v);
}

fn asciiBuffer(self: *FnLowerer, ty: TypeId) bool {
    const base = self.tctx.derefAll(ty);
    if (base == typeck.TY_STR or self.tctx.sliceElemType(ty) == typeck.TY_U8) return true;
    if (base >= self.tctx.types.len) return false;
    const tag = self.tctx.types.items(.tag)[base];
    return tag == .string_ty or ((tag == .array or tag == .vec_ty) and !self.isDeque(base) and self.bufferElem(base) == typeck.TY_U8);
}

fn asciiBytes(self: *FnLowerer, source: Val, lower: bool, other: ?Val, string: bool) !Val {
    const b = &self.b;
    const src = try self.coerceToByteSlice(source);
    const hdr = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const iv = self.allocVarId();
    const equal = self.allocVarId();
    try b.writeVar(iv, b.current_block, try b.constU64(0));
    const out: ?Val = if (other == null) blk: {
        const buf = if (string) try self.newBuffer(try self.tctx.internString(self.gpa)) else try self.newVec(typeck.TY_U8);
        _ = try self.reserveVec(buf, typeck.TY_U8, src.len);
        break :blk buf;
    } else null;
    const data = if (out) |buf| try b.load64(buf.val, 0) else null;
    if (other) |rhs| {
        const same = try b.cmp(.cmp_eq, src.len, rhs.len);
        try b.writeVar(equal, b.current_block, same);
        try b.branch(same, hdr, done);
    } else try b.jump(hdr);
    b.switchToBlock(hdr);
    const i = try b.readVar(iv, hdr);
    try b.branch(try b.cmp(.cmp_ult, i, src.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const byte = try self.asciiCase(try b.load8(try b.gep(src.val, i, 1), 0), lower);
    try b.writeVar(iv, body, try b.add(i, try b.constU64(1)));
    if (other) |rhs| {
        const right = try b.load8(try b.gep(rhs.val, i, 1), 0);
        const same = try b.cmp(.cmp_eq, byte, try self.asciiCase(right, true));
        try b.writeVar(equal, body, same);
        try b.branch(same, hdr, done);
    } else {
        try b.store8(try b.gep(data.?, i, 1), byte, 0);
        try b.jump(hdr);
    }
    try b.sealBlock(hdr);
    b.switchToBlock(done);
    try b.sealBlock(done);
    if (out) |buf| {
        try b.store64(buf.val, src.len, 8);
        return buf;
    }
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.readVar(equal, done) };
}

pub fn charOrByteMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const x = try self.loadThroughRefs(recv);
    if (x.ty == typeck.TY_CHAR) {
        if (std.meta.stringToEnum(CharProperty, name)) |property| {
            if (args.len != 0) return error.UnsupportedConstruct;
            return try self.charProperty(x.val, property);
        }
        if (args.len == 0 and std.mem.eql(u8, name, "len_utf8")) {
            const encoded = try self.charBytes(x.val);
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = encoded.len };
        }
        if (args.len == 1 and std.mem.eql(u8, name, "encode_utf8")) {
            // Infer the element width before allocating a temporary like &mut [0; 4].
            const dst_ty = try self.mutableSliceRef(typeck.TY_SLICE_U8);
            const dst = try self.coercePair(try self.lowerExprWithHint(args[0], dst_ty), dst_ty);
            if (dst.kind != .slice or dst.ty != dst_ty) return error.UnsupportedConstruct;
            const encoded = try self.charBytes(x.val);
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ule, encoded.len, dst.len));
            const hdr = try self.b.createBlock();
            const body = try self.b.createBlock();
            const done = try self.b.createBlock();
            const iv = self.allocVarId();
            try self.b.writeVar(iv, self.b.current_block, try self.b.constU64(0));
            try self.b.jump(hdr);
            self.b.switchToBlock(hdr);
            const cur = try self.b.readVar(iv, hdr);
            try self.b.branch(try self.b.cmp(.cmp_ult, cur, encoded.len), body, done);
            self.b.switchToBlock(body);
            try self.b.sealBlock(body);
            const byte = try self.b.load8(try self.b.gep(encoded.val, cur, 1), 0);
            try self.b.store8(try self.b.gep(dst.val, cur, 1), byte, 0);
            try self.b.writeVar(iv, body, try self.b.add(cur, try self.b.constU64(1)));
            try self.b.jump(hdr);
            try self.b.sealBlock(hdr);
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
            return .{ .kind = .slice, .ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, true), .val = dst.val, .len = encoded.len };
        }
    }
    const op = std.meta.stringToEnum(AsciiMethod, name) orelse return null;
    if (args.len != @intFromBool(op == .eq_ignore_ascii_case)) return error.UnsupportedConstruct;
    const v = x.val;
    const b = &self.b;
    const result = switch (op) {
        .is_ascii => try b.cmp(.cmp_ule, v, try b.constU64(0x7f)),
        .is_ascii_digit => try self.scalarRange(v, '0', '9'),
        .is_ascii_lowercase => try self.scalarRange(v, 'a', 'z'),
        .is_ascii_uppercase => try self.scalarRange(v, 'A', 'Z'),
        .is_ascii_alphabetic, .is_ascii_alphanumeric, .is_ascii_hexdigit => blk: {
            const folded = try b.bitOr(v, try b.constU64(0x20));
            const letter = try self.scalarRange(folded, 'a', if (op == .is_ascii_hexdigit) 'f' else 'z');
            if (op == .is_ascii_alphabetic) break :blk letter;
            break :blk try b.bitOr(letter, try self.scalarRange(v, '0', '9'));
        },
        .is_ascii_whitespace => blk: {
            // Rust excludes vertical tab (0x0b).
            const line = try b.bitOr(try self.scalarRange(v, 9, 10), try self.scalarRange(v, 12, 13));
            break :blk try b.bitOr(line, try b.cmp(.cmp_eq, v, try b.constU64(' ')));
        },
        .is_ascii_control => try b.bitOr(try b.cmp(.cmp_ule, v, try b.constU64(31)), try b.cmp(.cmp_eq, v, try b.constU64(127))),
        .is_control => blk: {
            if (x.ty != typeck.TY_CHAR) return null;
            break :blk try b.bitOr(try b.cmp(.cmp_ule, v, try b.constU64(0x1f)), try self.scalarRange(v, 0x7f, 0x9f));
        },
        .is_ascii_graphic => try self.scalarRange(v, '!', '~'),
        .is_ascii_punctuation => try b.bitOr(
            try b.bitOr(try self.scalarRange(v, '!', '/'), try self.scalarRange(v, ':', '@')),
            try b.bitOr(try self.scalarRange(v, '[', 0x60), try self.scalarRange(v, '{', '~')),
        ),
        .to_ascii_lowercase, .to_ascii_uppercase => return Val{
            .kind = .scalar,
            .ty = x.ty,
            .val = try self.asciiCase(v, op == .to_ascii_lowercase),
        },
        .eq_ignore_ascii_case => blk: {
            const other = try self.lowerExpr(args[0]);
            if (self.tctx.derefType(other.ty) != x.ty or other.ty == x.ty) return error.UnsupportedConstruct;
            const y = try self.loadThroughRefs(other);
            break :blk try b.cmp(.cmp_eq, try self.asciiCase(v, true), try self.asciiCase(y.val, true));
        },
    };
    return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = result };
}

pub fn mapInputHint(self: *FnLowerer, callback: NodeIndex) !TypeId {
    const a = self.ast();
    switch (a.nodes.items(.tag)[callback]) {
        .expr_closure => {
            const info = a.closureInfo(callback);
            if (info.param_count == 1 and info.param_pairs[1] != parser.null_node)
                return resolveLowerTypeInAst(self.ast(), self.gpa, self.ws, self.res, self.tctx, self.file_id, info.param_pairs[1], &self.localSubst());
        },
        .expr_path => {
            const path = self.collectPathSegments(a.nodes.items(.lhs)[callback], a.nodes.items(.rhs)[callback]);
            const item = try self.hintCallItem(path) orelse return typeck.TY_ERROR;
            const sig = self.tctx.fn_sigs.get(item) orelse return typeck.TY_ERROR;
            const params = self.tctx.fnSigParams(sig);
            if (params.len == 1) return params[0].ty;
        },
        else => {},
    }
    return typeck.TY_ERROR;
}

fn avalanche(self: *FnLowerer, seed: ValueId) !ValueId {
    const b = &self.b;
    var x = seed;
    for ([_]u64{ 0xbf58476d1ce4e5b9, 0x94d049bb133111eb }, [_]u64{ 30, 27 }) |factor, shift| {
        x = try b.mul(try b.bitXor(x, try b.lsr(x, try b.constU64(shift))), try b.constU64(factor));
    }
    return b.bitXor(x, try b.lsr(x, try b.constU64(31)));
}

pub fn hashState(self: *FnLowerer, comptime random: bool, seed: ?ValueId) !Val {
    const sym = try self.ws.interner.intern(self.gpa, if (random) "$hash::RandomState" else "$hash::DefaultHasher");
    const ty = for (self.tctx.types.items(.tag), 0..) |tag, i| {
        if (tag == .struct_ty and self.tctx.structNameSym(@intCast(i)) == sym) break @as(TypeId, @intCast(i));
    } else try self.tctx.createAnonStruct(self.gpa, sym, &.{try self.ws.interner.intern(self.gpa, "state")}, &.{typeck.TY_U64});
    const slot = try self.emitEntryAlloca(8, 8);
    const state = seed orelse try avalanche(self, try self.b.bitXor(try self.nowNanos(), slot));
    try self.b.store64(slot, state, 0);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

fn randomConstructor(self: *FnLowerer, node: NodeIndex) bool {
    const a = self.ast();
    if (a.nodes.items(.tag)[node] != .expr_call or a.callArgs(node).len != 0) return false;
    const callee = a.nodes.items(.lhs)[node];
    if (a.nodes.items(.tag)[callee] != .expr_path) return false;
    const path = self.collectPathSegments(a.nodes.items(.lhs)[callee], a.nodes.items(.rhs)[callee]);
    if (path.len < 2 or !std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "RandomState")) return false;
    const method = self.tokSlice(path.toks[path.len - 1]);
    return std.mem.eql(u8, method, "new") or std.mem.eql(u8, method, "default");
}

fn hashMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const ty = self.tctx.derefAll(recv.ty);
    const b = &self.b;
    if (args.len == 0 and std.mem.eql(u8, name, "build_hasher") and self.tctx.types.items(.tag)[ty] == .generic_param and
        std.mem.eql(u8, self.ws.interner.get(@fromBackingInt(@intCast(self.tctx.types.items(.a)[ty]))), "RandomState"))
        return try hashState(self, false, (try self.loadThroughRefs(recv)).val);
    const owner = self.ws.interner.get(self.tctx.structNameSym(ty) orelse return null);
    if (args.len == 0 and std.mem.eql(u8, name, "build_hasher") and std.mem.eql(u8, owner, "$hash::RandomState"))
        return try hashState(self, false, try b.load64((try self.loadThroughRefs(recv)).val, 0));
    if (!std.mem.eql(u8, owner, "$hash::DefaultHasher")) return null;
    const slot = (try self.loadThroughRefs(recv)).val;
    if (args.len == 0 and std.mem.eql(u8, name, "finish"))
        return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try avalanche(self, try b.load64(slot, 0)) };
    if (args.len != 1) return null;
    // Integer writes use the same FNV-1a stream as their native byte representation.
    const bytes: Val = if (std.mem.eql(u8, name, "write"))
        try self.coerceToByteSlice(try self.lowerExprWithHint(args[0], typeck.TY_SLICE_U8))
    else blk: {
        if (!std.mem.startsWith(u8, name, "write_")) return null;
        const int = primitiveFromName(name[6..]) orelse return null;
        if (!self.tctx.isInt(int)) return null;
        const layout = self.tctx.layoutOf(int);
        const ptr = try self.emitEntryAlloca(layout.size, layout.@"align");
        try self.emitStoreTyped(ptr, 0, int, try self.lowerExprWithHint(args[0], int));
        break :blk .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = try b.constU64(layout.size) };
    };
    const cursor = try self.iteratorCounter();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(cursor, head);
    try b.branch(try b.cmp(.cmp_ult, i, bytes.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const byte = try b.load8(try b.gep(bytes.val, i, 1), 0);
    const x = try b.bitXor(try b.load64(slot, 0), byte);
    try b.store64(slot, try b.mul(x, try b.constU64(0x100000001b3)), 0);
    try b.writeVar(cursor, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

fn literalAddressType(self: *FnLowerer, node: NodeIndex) !TypeId {
    if (self.ast().nodes.items(.tag)[node] != .expr_literal) return typeck.TY_ERROR;
    const tok = self.ast().nodes.items(.main_tok)[node];
    const tag = self.lexed().tokens.items(.tag)[tok];
    if (tag != .str_lit and tag != .raw_str_lit) return typeck.TY_ERROR;
    const bytes = try lexer.unescapeStringLit(self.gpa, self.tokSlice(tok), tag);
    defer self.gpa.free(bytes);
    // Infer only the shape. parseValue checks octet and port bounds at runtime.
    var parts = std.mem.splitScalar(u8, bytes, ':');
    var octets = std.mem.splitScalar(u8, parts.first(), '.');
    for (0..4) |_| {
        const octet = octets.next() orelse return typeck.TY_ERROR;
        if (octet.len == 0) return typeck.TY_ERROR;
        for (octet) |byte| if (!std.ascii.isDigit(byte)) return typeck.TY_ERROR;
    }
    if (octets.next() != null) return typeck.TY_ERROR;
    const port = parts.next();
    if (port) |digits| {
        if (digits.len == 0 or parts.next() != null) return typeck.TY_ERROR;
        for (digits) |byte| if (!std.ascii.isDigit(byte)) return typeck.TY_ERROR;
    }
    const name = try self.ws.interner.intern(self.gpa, if (port != null) "$net::SocketAddr" else "$net::Ipv4Addr");
    for (self.tctx.types.items(.tag), 0..) |kind, i| {
        if (kind == .struct_ty and self.tctx.structNameSym(@intCast(i)) == name) return @intCast(i);
    }
    const ip = try self.ws.interner.intern(self.gpa, "ip");
    if (port == null) return self.tctx.createAnonStruct(self.gpa, name, &.{ip}, &.{typeck.TY_U32});
    const port_name = try self.ws.interner.intern(self.gpa, "port");
    return self.tctx.createAnonStruct(self.gpa, name, &.{ ip, port_name }, &.{ typeck.TY_U32, typeck.TY_U16 });
}

// The generic Debug formatter has no implicit fixed-point precision.
// Keep custom Debug implementations authoritative and give direct f64
// fields an explicit precision when rendering a derived record.
fn formatBuilderField(self: *FnLowerer, dest: Val, arg: Val) anyerror!void {
    const v = try self.loadThroughRefs(arg);
    const ctx = self.tctx;
    if (v.ty == typeck.TY_F64) return self.formatFixed(dest, v.val, ".6");
    if (v.ty >= ctx.types.len or ctx.types.items(.tag)[v.ty] != .struct_ty)
        return self.formatValue(dest, arg, "?");
    const id = ctx.types.items(.a)[v.ty];
    const start = ctx.structs.items(.field_start)[id];
    const count = ctx.structs.items(.field_len)[id];
    if (ctx.structs.items(.is_tuple)[id] or std.mem.indexOfScalar(TypeId, ctx.fields.items(.ty)[start..][0..count], typeck.TY_F64) == null)
        return self.formatValue(dest, arg, "?");
    if (self.formatMethod(v.ty, "Debug")) |method| {
        return self.callFormatter(dest, v, method);
    } else |err| if (err != error.UnknownFunction) return err;
    try self.formatLiteral(dest, self.ws.interner.get(ctx.structs.items(.name)[id]));
    try self.formatLiteral(dest, " { ");
    for (0..count) |i| {
        const field = ctx.lookupStructFieldByIndex(v.ty, @intCast(i)) orelse return error.UnsupportedConstruct;
        const name = ctx.fields.items(.name)[start + i];
        if (field.ty != typeck.TY_F64) {
            try self.debugField(dest, i, name, v.val, field.offset, field.ty);
        } else {
            if (i != 0) try self.formatLiteral(dest, ", ");
            try self.formatLiteral(dest, self.ws.interner.get(name));
            try self.formatLiteral(dest, ": ");
            try self.formatFixed(dest, try self.b.load64(v.val, field.offset), ".6");
        }
    }
    try self.formatLiteral(dest, " }");
}

pub fn lowerMethodCall(self: *FnLowerer, call_node: NodeIndex, name_tok: u32, recv_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    const meth_name = self.tokSlice(name_tok);
    const args = self.ast().methodCallArgs(call_node);
    if (try self.collectionEntry(recv_node, meth_name, args)) |result| return result;
    if (args.len == 0 and std.mem.eql(u8, meth_name, "build_hasher") and randomConstructor(self, recv_node))
        return hashState(self, false, null);

    // Evaluate receiver carefully: if it's an lvalue aggregate, preserve its address so `&mut self` mutates in place!
    const unwrap_result = (args.len == 0 and (std.mem.eql(u8, meth_name, "unwrap") or std.mem.eql(u8, meth_name, "unwrap_unchecked"))) or
        (args.len == 1 and (std.mem.eql(u8, meth_name, "expect") or
            std.mem.eql(u8, meth_name, "unwrap_or") or std.mem.eql(u8, meth_name, "unwrap_or_else")));
    const as_bstr = args.len == 0 and std.mem.eql(u8, meth_name, "as_bstr");
    const recv_hint: TypeId = if (as_bstr and self.ast().nodes.items(.tag)[recv_node] == .expr_array)
        typeck.TY_SLICE_U8
    else if (unwrap_result and hint_ty != typeck.TY_ERROR)
        try self.tctx.internResult(self.gpa, hint_ty, typeck.TY_I64)
    else if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty and
        (std.mem.eql(u8, meth_name, "or") or std.mem.eql(u8, meth_name, "xor") or std.mem.eql(u8, meth_name, "filter") or std.mem.eql(u8, meth_name, "inspect")))
        hint_ty
    else if (args.len == 0 and std.mem.eql(u8, meth_name, "flatten") and hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
        try self.tctx.internOption(self.gpa, hint_ty)
    else if (args.len == 1 and std.mem.eql(u8, meth_name, "map")) blk: {
        // map can change the success type. Only its input constrains the receiver.
        const input = try self.mapInputHint(args[0]);
        if (input == typeck.TY_ERROR) break :blk typeck.TY_ERROR;
        if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
            break :blk try self.tctx.internOption(self.gpa, input);
        break :blk try self.tctx.internResult(self.gpa, input, typeck.TY_ERROR);
    } else if (args.len == 1 and hint_ty != typeck.TY_ERROR and
        (std.mem.eql(u8, meth_name, "map_err") or std.mem.eql(u8, meth_name, "or_else")))
    blk: {
        if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty and
            std.mem.eql(u8, meth_name, "or_else")) break :blk hint_ty;
        const ok_ty = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
            self.tctx.types.items(.a)[hint_ty]
        else
            hint_ty;
        break :blk try self.tctx.internResult(self.gpa, ok_ty, typeck.TY_ERROR);
    } else if (args.len == 1 and (std.mem.eql(u8, meth_name, "context") or std.mem.eql(u8, meth_name, "with_context")) and
        hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
        // Context preserves the success type. The receiver determines its own error type.
        try self.tctx.internResult(self.gpa, self.tctx.types.items(.a)[hint_ty], typeck.TY_ERROR)
    else if (args.len == 1 and (std.mem.eql(u8, meth_name, "ok_or") or std.mem.eql(u8, meth_name, "ok_or_else")) and
        hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
        try self.tctx.internOption(self.gpa, self.tctx.types.items(.a)[hint_ty])
    else if (args.len == 0 and std.mem.eql(u8, meth_name, "into_iter") and
        hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .vec_ty and self.tctx.types.items(.b)[hint_ty] == 1)
        try self.tctx.internVec(self.gpa, self.tctx.types.items(.a)[hint_ty])
    else if (args.len == 0 and std.mem.eql(u8, meth_name, "ok") and
        hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
        try self.tctx.internResult(self.gpa, self.tctx.types.items(.a)[hint_ty], typeck.TY_I64)
    else if (std.mem.eql(u8, meth_name, "concat") and args.len == 0) blk: {
        if (self.tctx.sliceElemType(hint_ty)) |elem| {
            const inner = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false);
            break :blk try self.tctx.internSlice(self.gpa, inner);
        }
        break :blk typeck.TY_ERROR;
    } else typeck.TY_ERROR;
    // A clone borrows its receiver. Lvalue lookup can already dereference
    // a boxed local, losing the distinction between Box<T>, Arc<T> and T.
    const cloning = args.len == 0 and std.mem.eql(u8, meth_name, "clone");
    // A status-only temporary is dropped immediately after the probe.
    const saved_probe = self.lock_probe;
    defer self.lock_probe = saved_probe;
    if (args.len == 0 and (std.mem.eql(u8, meth_name, "is_ok") or std.mem.eql(u8, meth_name, "is_err")))
        self.lock_probe = recv_node;
    // Into consumes the original value. Projecting a local &[T; N] to
    // its array place would discard the reference needed by From<&H>.
    const into = args.len == 0 and std.mem.eql(u8, meth_name, "into");
    const as_mut = args.len == 0 and std.mem.eql(u8, meth_name, "as_mut");
    const recv_lv = if (cloning or ((into or as_mut) and try self.localPathSym(recv_node) != .empty))
        null
    else
        try self.lowerPlaceAddr(recv_node, .receiver);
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
    if (std.mem.startsWith(u8, meth_name, "write") or std.mem.eql(u8, meth_name, "finish") or std.mem.eql(u8, meth_name, "build_hasher"))
        if (try hashMethod(self, recv, meth_name, args)) |value| return value;
    const target = if (hint_ty == typeck.TY_ERROR and (as_mut or (args.len == 0 and std.mem.eql(u8, meth_name, "as_ref"))))
        try self.traitBoundTarget(recv_node, recv.ty, if (as_mut) .AsMut else .AsRef)
    else
        hint_ty;
    return self.dispatchMethod(call_node, recv_node, meth_name, target, recv, recv_lv, 0);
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
    for (0..8) |_| {
        const method = try self.derefMethod(ty, false) orelse break;
        const spec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, method, ty, @splat(typeck.TY_ERROR), @splat(0), false);
        ty = self.tctx.derefAll(spec.ret_ty);
        const owner = self.tctx.structNameSym(ty) orelse break;
        if (try self.lookupDotMethod(ty, owner, name)) |item| {
            const target = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, item, ty, @splat(typeck.TY_ERROR), @splat(0), false);
            return target.param_len != 0 and target.params[0].is_self and self.tctx.types.items(.tag)[target.params[0].ty] == .ref_mut;
        }
    }
    const spelling = self.ws.interner.get(name);
    for ([_][]const u8{
        "push",        "push_str",        "pop",           "clear",              "truncate",              "extend",        "extend_from_slice",
        "insert",      "replace",         "get_or_insert", "get_or_insert_with", "get_or_insert_default", "remove",        "swap_remove",
        "sort",        "sort_by",         "sort_by_key",   "sort_unstable",      "split_off",             "splice",        "retain_mut",
        "dedup",       "dedup_by",        "dedup_by_key",  "reverse",            "swap",                  "drain",         "retain",
        "resize",      "resize_with",     "append",        "reserve",            "reserve_exact",         "shrink_to_fit", "shrink_to",
        "copy_within", "copy_from_slice", "fill",          "fill_with",          "write",                 "write_all",     "write_fmt",
        "flush",       "read",            "read_exact",    "read_to_end",        "read_to_string",        "next",          "next_back",
        "iter_mut",    "as_mut",          "as_mut_slice",  "as_mut_ptr",         "swap",                  "get_mut",       "first_mut",
        "last_mut",    "entry",           "try_reserve",   "try_reserve_exact",  "pop_first",             "replace_range", "each_mut",
    }) |builtin_name| {
        if (std.mem.eql(u8, spelling, builtin_name)) return true;
    }
    return false;
}

pub fn callRefBlanket(self: *FnLowerer, item: ItemId, recv: Val, call_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    const tree = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[item]];
    const pattern = tree.implInfo(self.res.items.items(.impl_node)[item]).self_ty;
    var value = recv;
    if (tree.nodes.items(.rhs)[pattern] == 0 and self.tctx.types.items(.tag)[recv.ty] == .ref_mut)
        value.ty = try self.tctx.internRef(self.gpa, self.tctx.derefType(recv.ty), false);
    return self.emitGenericItemCall(item, value.ty, value, self.ast().methodCallArgs(call_node), self.ast().method_turbofish.get(call_node), hint_ty);
}

pub fn dispatchMethod(self: *FnLowerer, call_node: NodeIndex, recv_node: NodeIndex, meth_name: []const u8, hint_ty: TypeId, initial: Val, recv_lv: ?LvalueAddr, depth: usize) anyerror!Val {
    if (self.recovering and initial.ty == typeck.TY_ERROR) return self.poisonVal();
    const args = self.ast().methodCallArgs(call_node);
    const unwrap_unchecked = args.len == 0 and std.mem.eql(u8, meth_name, "unwrap_unchecked");
    const cloning = args.len == 0 and std.mem.eql(u8, meth_name, "clone");
    var recv = initial;
    if (args.len == 1 and std.mem.eql(u8, meth_name, "read_exact"))
        return readExact(self, recv_node, recv, recv_lv, args[0]);
    const manual_ty = self.tctx.derefAll(recv.ty);
    if (self.tctx.isManuallyDrop(manual_ty) and !cloning) {
        const ptr = (try self.loadThroughRefs(recv)).val;
        const inner = self.tctx.types.items(.a)[manual_ty];
        return self.dispatchMethod(call_node, recv_node, meth_name, hint_ty, try self.emitLoadTyped(ptr, 0, inner), .{ .ptr = ptr, .ty = inner }, depth + 1);
    }
    if (std.meta.stringToEnum(WriterOp, meth_name)) |op| {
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
    if (recv.lazy_payload_ref and args.len == 1 and std.mem.eql(u8, meth_name, "with")) {
        recv.lazy_payload_ref = false;
        return self.invokeInlineCallable(args[0], recv, hint_ty);
    }
    if (recv.lazy_payload_ref and args.len == 1 and std.mem.eql(u8, meth_name, "try_with")) {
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
    const raw_tag = self.tctx.types.items(.tag)[recv.ty];
    if (raw_tag == .ptr_const or raw_tag == .ptr_mut) {
        if (pointerOp(meth_name, args.len, true)) |op| return self.pointerOperation(recv, op, args);
        if (args.len == 0 and std.mem.eql(u8, meth_name, "cast")) {
            const target = if (self.ast().method_turbofish.get(call_node)) |span|
                try self.resolveTypeSpan(span[0], span[1] + @as(u32, @intFromBool(self.lexed().tokens.items(.tag)[span[1]] == .shr)))
            else if (self.tctx.types.items(.tag)[hint_ty] == raw_tag)
                self.tctx.derefType(hint_ty)
            else
                return error.UnsupportedConstruct;
            const ty = try self.tctx.internPtr(self.gpa, target, raw_tag == .ptr_mut);
            if (target == typeck.TY_ERROR or isPairType(self.tctx, ty)) return error.UnsupportedConstruct;
            return .{ .kind = .scalar, .ty = ty, .val = recv.val };
        }
        if (args.len == 1) {
            if (std.meta.stringToEnum(PointerMath, meth_name)) |op| return self.pointerMath(recv, op, args[0]);
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "is_null"))
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, recv.val, try self.b.constU64(0)) };
        const mutable = std.mem.eql(u8, meth_name, "as_mut");
        if (args.len == 0 and (mutable or std.mem.eql(u8, meth_name, "as_ref"))) {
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
                    return self.emitGenericItemCall(item, recv.ty, recv, args, self.ast().method_turbofish.get(call_node), hint_ty);
            }
        }
    }
    // A generic &mut R can itself borrow a reader reference. Keep the
    // innermost borrow so slice reads advance the caller's cursor.
    if ((args.len == 1 and (std.mem.eql(u8, meth_name, "read") or std.mem.eql(u8, meth_name, "write_all"))) or
        (args.len == 0 and std.mem.eql(u8, meth_name, "flush")))
    {
        // Resolve the parameter before walking nested reader or writer borrows.
        if (self.tctx.types.items(.tag)[self.tctx.derefAll(recv.ty)] == .generic_param)
            recv.ty = try self.tctx.substituteType(self.gpa, recv.ty, &self.subst);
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
        const mutable = std.mem.eql(u8, meth_name, "as_mut") or std.mem.eql(u8, meth_name, "deref_mut");
        if (mutable or std.mem.eql(u8, meth_name, "as_ref") or std.mem.eql(u8, meth_name, "deref") or
            std.mem.eql(u8, meth_name, "borrow"))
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
            if (std.mem.eql(u8, meth_name, "into_owned")) return self.cowOwned(recv, cow_recv_ty, false);
            if (std.mem.eql(u8, meth_name, "to_mut")) return self.cowOwned(recv, cow_recv_ty, true);
        }
        recv = try self.coerceToByteSlice(recv);
        if (args.len == 0 and std.mem.eql(u8, meth_name, "deref")) return recv;
        if (args.len == 0 and std.mem.eql(u8, meth_name, "as_ref")) {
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
    if (args.len == 0 and time_ty == typeck.TY_ORDERING and std.mem.eql(u8, meth_name, "reverse")) {
        const order = try self.loadThroughRefs(recv);
        return .{ .kind = .scalar, .ty = time_ty, .val = try self.b.sub(try self.b.constU64(0), order.val) };
    }
    if (try @import("stdlib.zig").mpscMethod(self, recv, time_ty, meth_name, args, hint_ty, recv_node)) |res| return res;
    if (args.len == 1 and std.mem.eql(u8, meth_name, "spawn") and self.tctx.hostType(.Scope) == self.tctx.derefAll(recv.ty))
        return self.spawnThread(args[0]);
    const finished = std.mem.eql(u8, meth_name, "is_finished");
    if (args.len == 0 and (finished or std.mem.eql(u8, meth_name, "join"))) {
        const dyn_sym = self.tctx.dynTraitSym(recv.ty);
        const marker = dyn_sym orelse self.tctx.structNameSym(recv.ty);
        if (marker != null and std.mem.eql(u8, self.ws.interner.get(marker.?), typeck.TypeContext.join_handle_name)) {
            const result = if (dyn_sym != null) blk: {
                var task = try self.loadThroughRefs(recv);
                const state = task.val;
                if (finished) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.atomicLoad(.u64, try self.b.gep(state, try self.b.constU64(@import("stdlib.zig").ThreadBlock.finished), 1)) };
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
    if (args.len == 0 and (std.mem.eql(u8, meth_name, "valid_up_to") or std.mem.eql(u8, meth_name, "error_len")) and self.tctx.derefAll(recv.ty) == try self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "Utf8Error"))) {
        const detail = if (recv.ty == self.tctx.derefAll(recv.ty)) recv.val else try self.b.load64(recv.val, 0);
        if (std.mem.eql(u8, meth_name, "valid_up_to")) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.lsr(detail, try self.b.constU64(2)) };
        const n = try self.b.bitAnd(detail, try self.b.constU64(3));
        const opt = try self.emitOptionSome(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = n }, typeck.TY_ERROR);
        try self.b.store64(opt.val, try self.b.cmp(.cmp_ne, n, try self.b.constU64(0)), 0);
        return opt;
    }
    const buffer_ty = self.tctx.derefAll(recv.ty);
    // Resolve shared string views before looking up unrelated trait impls
    // on the buffer owner. All these views borrow the same pointer and length.
    if (args.len == 0 and std.mem.eql(u8, meth_name, "as_ref") and
        (buffer_ty == typeck.TY_STR or self.tctx.types.items(.tag)[buffer_ty] == .string_ty) and
        (hint_ty == typeck.TY_SLICE_U8 or
            (self.tctx.types.items(.tag)[hint_ty] == .ref_imm and self.tctx.derefType(hint_ty) == typeck.TY_STR)))
    {
        var view = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
        view.ty = hint_ty;
        return view;
    }
    if (args.len == 0 and buffer_ty == try self.tctx.internIoError(self.gpa)) {
        inline for (.{ "kind", "raw_os_error", "get_ref", "into_inner", "downcast" }) |method| {
            if (std.mem.eql(u8, meth_name, method)) return self.ioErrorMethod(try self.loadThroughRefs(recv), meth_name, call_node);
        }
    }
    if (args.len == 0 and self.isAnyhowError(buffer_ty)) {
        if (std.mem.eql(u8, meth_name, "chain")) {
            const source = try self.loadThroughRefs(recv);
            const cursor = self.allocVarId();
            try self.b.writeVar(cursor, self.b.current_block, source.val);
            return self.iteratorHandle(.{ .source = source, .builtin = .causes, .index = cursor, .end = try self.iteratorCounter() });
        }
        if (std.mem.eql(u8, meth_name, "downcast_ref")) {
            const span = self.ast().method_turbofish.get(call_node) orelse return error.UnsupportedConstruct;
            const target = try self.resolveTypeSpan(span[0], span[1]);
            if (target == typeck.TY_ERROR) return error.UnsupportedConstruct;
            const reference = try self.tctx.internRef(self.gpa, target, false);
            const payload = try self.b.load64(recv.val, 16);
            const actual = try self.b.load64(payload, 0);
            const ptr = try self.b.gep(payload, try self.b.constU64(16), 1);
            const result = try self.emitOptionSome(.{ .kind = .scalar, .ty = reference, .val = ptr }, typeck.TY_ERROR);
            try self.b.store64(result.val, try self.b.cmp(.cmp_eq, actual, try self.b.constU64(target)), 0);
            return result;
        }
    }
    if (buffer_ty < self.tctx.types.len and self.tctx.types.items(.tag)[buffer_ty] == .string_ty) {
        const owner_id = self.tctx.types.items(.a)[buffer_ty];
        const owner: SymId = if (owner_id == 0) try self.ws.interner.intern(self.gpa, "String") else @fromBackingInt(@intCast(owner_id));
        // PathBuf derefs to Path. Resolve its native borrow before the
        // shared buffer ABI can dispatch to an unrelated AsRef on str.
        if (args.len == 0 and std.mem.eql(u8, meth_name, "as_ref") and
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
            return self.emitGenericItemCall(item, buffer_ty, recv, args, self.ast().method_turbofish.get(call_node), hint_ty);
        if (args.len == 0 and std.mem.eql(u8, self.ws.interner.get(owner), "OsString")) {
            if (std.mem.eql(u8, meth_name, "as_encoded_bytes")) return self.coerceToByteSlice(try self.loadThroughRefs(recv));
            if (std.mem.eql(u8, meth_name, "into_vec")) return .{ .kind = .agg_ptr, .ty = try self.tctx.internVec(self.gpa, typeck.TY_U8), .val = recv.val };
            if (std.mem.eql(u8, meth_name, "as_os_str")) {
                var view = try self.coerceToByteSlice(recv);
                view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
                return view;
            }
        }
        if (args.len == 0 and std.mem.eql(u8, self.ws.interner.get(owner), "std::string::FromUtf8Error")) {
            if (std.mem.eql(u8, meth_name, "into_bytes")) return .{ .kind = .agg_ptr, .ty = try self.tctx.internVec(self.gpa, typeck.TY_U8), .val = (try self.loadThroughRefs(recv)).val };
            if (std.mem.eql(u8, meth_name, "as_bytes")) return self.coerceToByteSlice(try self.loadThroughRefs(recv));
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "into_string") and std.mem.eql(u8, self.ws.interner.get(owner), "OsString")) {
            const bytes = try self.coerceToByteSlice(recv);
            const valid = try self.b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ bytes.val, bytes.len });
            const string = try self.tctx.internString(self.gpa);
            const result = try self.emitResultOk(.{ .kind = .agg_ptr, .ty = string, .val = recv.val }, try self.tctx.internResult(self.gpa, string, buffer_ty));
            try self.b.store64(result.val, try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0)), 0);
            return result;
        }
    }
    if (args.len == 0 and std.mem.eql(u8, meth_name, "parse")) {
        const parse_source = self.tctx.derefAll(recv.ty);
        if (parse_source == typeck.TY_STR or self.tctx.types.items(.tag)[parse_source] == .string_ty) {
            var target = if (self.ast().method_turbofish.get(call_node)) |span|
                try self.resolveTypeSpan(span[0], span[1])
            else if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
                self.tctx.types.items(.a)[hint_ty]
            else
                hint_ty;
            if (target == typeck.TY_ERROR) target = try literalAddressType(self, recv_node);
            if (target != typeck.TY_ERROR and target != typeck.TY_VOID) return self.parseValue(target, recv);
        }
    }
    const cell_ty = self.tctx.derefAll(recv.ty);
    if (args.len == 0) {
        if (self.tctx.structNameSym(cell_ty)) |sym| {
            const name = self.ws.interner.get(sym);
            if (std.mem.eql(u8, name, "PoisonError") or std.mem.eql(u8, name, "$sync::PoisonError")) {
                if (std.mem.eql(u8, meth_name, "to_string"))
                    return self.copyBuffer(try self.tctx.internString(self.gpa), try self.literalBytes("poisoned lock", typeck.TY_SLICE_U8));
                const taking = std.mem.eql(u8, meth_name, "into_inner");
                const mutable = std.mem.eql(u8, meth_name, "get_mut");
                if (taking or mutable or std.mem.eql(u8, meth_name, "get_ref")) {
                    const field = self.tctx.lookupStructFieldByIndex(cell_ty, 0) orelse return error.UnsupportedConstruct;
                    const base = if (recv.ty == cell_ty and recv.kind == .scalar)
                        if (recv_lv) |lv| lv.ptr else (try self.referenceValue(recv, mutable)).val
                    else
                        (try self.loadThroughRefs(recv)).val;
                    if (taking) return self.emitLoadTyped(base, field.offset, field.ty);
                    return .{
                        .kind = .scalar,
                        .ty = try self.tctx.internRef(self.gpa, field.ty, mutable),
                        .val = try self.b.gep(base, try self.b.constU64(field.offset), 1),
                    };
                }
            }
        }
    }
    if (self.tctx.nonzero_usize) |ty| {
        if (cell_ty == ty and args.len == 0 and std.mem.eql(u8, meth_name, "get"))
            return self.emitLoadTyped((try self.loadThroughRefs(recv)).val, 0, typeck.TY_USIZE);
    }
    if (self.tctx.types.items(.tag)[cell_ty] == .weak_ty and args.len == 0) {
        const weak = try self.loadThroughRefs(recv);
        if (std.mem.eql(u8, meth_name, "clone")) return self.emitDeepClone(weak, weak.ty);
        if (std.mem.eql(u8, meth_name, "upgrade")) {
            const shared = try self.tctx.internArc(self.gpa, self.tctx.types.items(.a)[cell_ty]);
            const result = try self.emitOptionSome(.{ .kind = .scalar, .ty = shared, .val = weak.val }, typeck.TY_ERROR);
            const b = &self.b;
            const retry = try b.createBlock();
            const retain = try b.createBlock();
            const success = try b.createBlock();
            const done = try b.createBlock();
            const zero = try b.constU64(0);
            try b.store64(result.val, zero, 0);
            try b.branch(try b.cmp(.cmp_ne, weak.val, zero), retry, done);
            b.switchToBlock(retry);
            const strong = try b.sub(weak.val, try b.constU64(16));
            const count = try b.atomicLoad(.u64, strong);
            try b.branch(try b.cmp(.cmp_ne, count, zero), retain, done);
            b.switchToBlock(retain);
            try b.sealBlock(retain);
            const one = try b.constU64(1);
            const old = try b.atomicCas(.u64, strong, count, try b.add(count, one));
            try b.branch(try b.cmp(.cmp_eq, old, count), success, retry);
            try b.sealBlock(retry);
            b.switchToBlock(success);
            try b.sealBlock(success);
            try b.store64(result.val, one, 0);
            try b.jump(done);
            b.switchToBlock(done);
            try b.sealBlock(done);
            return result;
        }
    }
    if (self.tctx.types.items(.tag)[cell_ty] == .mutex_ty) {
        const ref_cell = self.tctx.types.items(.b)[cell_ty] == 2;
        const rw = self.tctx.types.items(.b)[cell_ty] == 1;
        const replacing = ref_cell and args.len == 1 and std.mem.eql(u8, meth_name, "replace");
        const resetting = ref_cell and args.len == 0 and std.mem.eql(u8, meth_name, "take");
        const reading = if (ref_cell)
            std.mem.eql(u8, meth_name, "borrow") or std.mem.eql(u8, meth_name, "try_borrow")
        else
            rw and (std.mem.eql(u8, meth_name, "read") or std.mem.eql(u8, meth_name, "try_read"));
        const writing = if (ref_cell)
            std.mem.eql(u8, meth_name, "borrow_mut") or std.mem.eql(u8, meth_name, "try_borrow_mut")
        else if (rw)
            std.mem.eql(u8, meth_name, "write") or std.mem.eql(u8, meth_name, "try_write")
        else
            std.mem.eql(u8, meth_name, "lock") or std.mem.eql(u8, meth_name, "try_lock");
        const taking = std.mem.eql(u8, meth_name, "into_inner");
        const direct = taking or std.mem.eql(u8, meth_name, "get_mut");
        if (replacing or resetting or (args.len == 0 and (reading or writing or direct))) {
            const cell = try self.loadThroughRefs(recv);
            const inner = self.tctx.types.items(.a)[cell_ty];
            const ptr = try self.b.gep(cell.val, try self.b.constU64(8), 1);
            if (replacing or resetting) {
                const replacement = if (replacing) (try lowerArgument(self, args[0], inner) orelse return self.poisonVal()) else try self.emitDefaultValue(inner);
                try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, try self.b.load64(cell.val, 0), try self.b.constU64(0)));
                var old = try self.emitLoadTyped(ptr, 0, inner);
                if (old.kind == .agg_ptr) {
                    const layout = self.tctx.layoutOf(inner);
                    old.val = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
                    try self.emitCopyBytes(old.val, ptr, layout.size);
                }
                try self.emitStoreTyped(ptr, 0, inner, replacement);
                return old;
            }
            // Zero is free, positive counts are readers, all ones is a writer.
            const zero = try self.b.constU64(0);
            const writer = try self.b.constU64(std.math.maxInt(u64));
            const nonblocking = std.mem.startsWith(u8, meth_name, "try_");
            const atomic = !ref_cell and !direct;
            const retry = if (atomic and !nonblocking) try self.b.createBlock() else null;
            if (retry) |loop| {
                try self.b.jump(loop);
                self.b.switchToBlock(loop);
            }
            const prior = if (!atomic) try self.b.load64(cell.val, 0) else if (reading) try self.b.atomicLoad(.u64, cell.val) else zero;
            const free = if (reading) try self.b.cmp(.cmp_ult, prior, try self.b.constU64(std.math.maxInt(u64) - 1)) else try self.b.cmp(.cmp_eq, prior, zero);
            const increment = if (reading) try self.b.constU64(1) else writer;
            const available = if (atomic) blk: {
                // A saturated reader count or active writer must remain unchanged.
                const desired = try self.b.add(prior, try self.b.select(.u64, free, increment, zero));
                const observed = try self.b.atomicCas(.u64, cell.val, prior, desired);
                break :blk try self.b.bitAnd(free, try self.b.cmp(.cmp_eq, observed, prior));
            } else free;
            if (retry) |loop| {
                const wait = try self.b.createBlock();
                const acquired = try self.b.createBlock();
                try self.b.branch(available, acquired, wait);
                self.b.switchToBlock(wait);
                try self.b.sealBlock(wait);
                try yieldAndRetry(self, loop);
                self.b.switchToBlock(acquired);
                try self.b.sealBlock(acquired);
            } else if (!nonblocking) try self.emitBoundsCheck(available);
            if (taking) {
                const payload = try self.emitLoadTyped(ptr, 0, inner);
                return if (ref_cell) payload else self.emitResultOk(payload, try self.tctx.internResult(self.gpa, inner, try poisonErrorType(self, inner)));
            }
            const change = try self.b.select(.u64, available, increment, zero);
            if (atomic and self.lock_probe == call_node) {
                _ = try self.b.atomicRmwSub(.u64, cell.val, change);
            } else if (!direct and self.lock_probe != call_node) {
                const bound = self.lock_binding == call_node;
                const delta = try self.emitEntryAlloca(8, 8);
                try self.b.store64(delta, change, 0);
                if (!atomic) try self.b.store64(cell.val, try self.b.add(prior, change), 0);
                try self.held_locks.append(self.gpa, .{
                    .slot = cell.val,
                    .atomic = atomic,
                    .delta = delta,
                    .depth = self.loops.items.len,
                    .binding = if (bound) self.locals.items.len else null,
                });
            }
            const guard = try self.tctx.internRef(self.gpa, inner, !reading);
            const reference = Val{ .kind = .scalar, .ty = guard, .val = ptr };
            if (ref_cell and !nonblocking) return reference;
            // A failed try-lock has no guard to recover.
            const err_ty = if (nonblocking) typeck.TY_ERROR else try poisonErrorType(self, guard);
            const result = try self.emitResultOk(reference, try self.tctx.internResult(self.gpa, guard, err_ty));
            if (nonblocking) try self.b.store64(result.val, try self.b.cmp(.cmp_eq, available, zero), 0);
            return result;
        }
    }
    if (self.tctx.structNameSym(cell_ty)) |once_sym| {
        if (std.mem.eql(u8, self.ws.interner.get(once_sym), "$std::sync::Once")) {
            const once = try self.loadThroughRefs(recv);
            if (args.len == 0 and std.mem.eql(u8, meth_name, "is_completed")) {
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, try self.b.atomicLoad(.u64, once.val), try self.b.constU64(1)) };
            }
            if (args.len == 1 and std.mem.eql(u8, meth_name, "call_once")) {
                const init_blk = try self.b.createBlock();
                const done_blk = try self.b.createBlock();
                const retry = try self.b.createBlock();
                const check = try self.b.createBlock();
                const wait = try self.b.createBlock();
                const zero = try self.b.constU64(0);
                try self.b.jump(retry);
                self.b.switchToBlock(retry);
                const observed = try self.b.atomicCas(.u64, once.val, zero, try self.b.constU64(2));
                try self.b.branch(try self.b.cmp(.cmp_eq, observed, zero), init_blk, check);
                self.b.switchToBlock(check);
                try self.b.sealBlock(check);
                try self.b.branch(try self.b.cmp(.cmp_eq, observed, try self.b.constU64(1)), done_blk, wait);
                self.b.switchToBlock(wait);
                try self.b.sealBlock(wait);
                try yieldAndRetry(self, retry);
                self.b.switchToBlock(init_blk);
                try self.b.sealBlock(init_blk);
                const cb = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
                _ = switch (self.tctx.types.items(.tag)[cb.ty]) {
                    .closure_ty => try self.emitClosureCall(cb.ty, cb, &.{}, typeck.TY_VOID),
                    .fn_ptr => try self.emitFnPointerCall(cb, &.{}),
                    else => return error.UnsupportedConstruct,
                };
                if (!self.isTerminated()) {
                    try self.b.atomicStore(.u64, once.val, try self.b.constU64(1));
                    try self.b.jump(done_blk);
                }
                self.b.switchToBlock(done_blk);
                try self.b.sealBlock(done_blk);
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
        }
    }
    if (self.tctx.types.items(.tag)[cell_ty] == .once_lock_ty)
        return self.onceLockMethod(try self.loadThroughRefs(recv), meth_name, args);
    if (self.tctx.types.items(.tag)[cell_ty] == .atomic_ty)
        return self.atomicMethod(try self.loadThroughRefs(recv), meth_name, args);
    if (self.tctx.types.items(.tag)[cell_ty] == .cell_ty) {
        const cell = try self.loadThroughRefs(recv);
        const inner = self.tctx.types.items(.a)[cell_ty];
        if (self.tctx.isMaybeUninit(cell_ty)) {
            if (args.len == 0 and (std.mem.eql(u8, meth_name, "assume_init") or std.mem.eql(u8, meth_name, "assume_init_read"))) {
                if (self.tctx.isAggregate(inner)) return self.emitSnapshot(cell.val, inner);
                return self.emitLoadTyped(cell.val, 0, inner);
            }
            const mut_ref = std.mem.eql(u8, meth_name, "assume_init_mut");
            if (args.len == 0 and (mut_ref or std.mem.eql(u8, meth_name, "assume_init_ref"))) {
                const ref_ty = try self.tctx.internRef(self.gpa, inner, mut_ref);
                return .{ .kind = .scalar, .ty = ref_ty, .val = cell.val };
            }
            if (args.len == 0 and std.mem.eql(u8, meth_name, "assume_init_drop")) {
                try self.dropValue(try self.emitLoadTyped(cell.val, 0, inner));
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            const mutable = std.mem.eql(u8, meth_name, "as_mut_ptr");
            if (args.len == 0 and (mutable or std.mem.eql(u8, meth_name, "as_ptr")))
                return .{ .kind = .scalar, .ty = try self.tctx.internPtr(self.gpa, inner, mutable), .val = cell.val };
            if (args.len == 1 and std.mem.eql(u8, meth_name, "write")) {
                try self.emitStoreTyped(cell.val, 0, inner, (try lowerArgument(self, args[0], inner) orelse return self.poisonVal()));
                return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner, true), .val = cell.val };
            }
            return error.UnsupportedConstruct;
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "into_inner"))
            return self.emitLoadTyped(cell.val, 0, inner);
        if (args.len == 0 and std.mem.eql(u8, meth_name, "get_mut"))
            return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner, true), .val = cell.val };
        const unsafe_cell = self.tctx.types.items(.b)[cell_ty] == 2;
        if (args.len == 0 and std.mem.eql(u8, meth_name, if (unsafe_cell) "get" else "as_ptr"))
            return .{ .kind = .scalar, .ty = try self.tctx.internPtr(self.gpa, inner, true), .val = cell.val };
        if (unsafe_cell) return error.UnsupportedConstruct;

        const replace = args.len == 1 and std.mem.eql(u8, meth_name, "replace");
        const take = args.len == 0 and std.mem.eql(u8, meth_name, "take");
        const set = args.len == 1 and std.mem.eql(u8, meth_name, "set");
        const get = args.len == 0 and std.mem.eql(u8, meth_name, "get");
        if (get) {
            if (!try self.isCopyPayload(inner)) return error.UnsupportedConstruct;
            return self.emitSnapshot(cell.val, inner);
        }
        if (set or replace or take) {
            // Evaluate first, since the argument can itself mutate this Cell.
            const next = if (take) try self.emitDefaultValue(inner) else (try lowerArgument(self, args[0], inner) orelse return self.poisonVal());
            // set is replace followed by dropping the displaced value. A
            // destructor observing this Cell must see the new payload.
            const old = if (set and try self.isCopyPayload(inner)) null else try self.emitSnapshot(cell.val, inner);
            try self.emitStoreTyped(cell.val, 0, inner, next);
            if (old) |value| {
                if (!set) return value;
                try self.dropValue(value);
            }
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
    }
    if (self.tctx.types.items(.tag)[self.tctx.derefAll(recv.ty)] == .string_ty) {
        if (args.len == 1 and (std.mem.eql(u8, meth_name, "write_str") or std.mem.eql(u8, meth_name, "write_fmt") or std.mem.eql(u8, meth_name, "pad"))) {
            try self.extendVec(recv, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
            return self.formatOk();
        }
        if (args.len == 1 and std.mem.eql(u8, meth_name, "write_char")) {
            const ch = (try lowerArgument(self, args[0], typeck.TY_CHAR) orelse return self.poisonVal());
            try self.pushChar(recv, try self.toScalar(ch));
            return self.formatOk();
        }
        if (args.len == 1 and std.mem.eql(u8, meth_name, "debug_struct")) {
            try self.extendVec(recv, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
            try self.formatLiteral(recv, " { ");
            return recv;
        }
        if (args.len == 2 and std.mem.eql(u8, meth_name, "field")) {
            const key = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            const value = (try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal());
            try self.extendVec(recv, key);
            try self.formatLiteral(recv, ": ");
            try formatBuilderField(self, recv, value);
            try self.formatLiteral(recv, ", ");
            return recv;
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "finish")) {
            try self.formatLiteral(recv, "}");
            return self.formatOk();
        }
    }
    if (self.tctx.isInt(recv.ty)) {
        if (try self.integerMethod(recv, meth_name, args)) |result| return result;
    }
    // Auto-deref `&int` receiver for methods like `w.to_le_bytes()` inside `.iter().flat_map(|w| w.to_le_bytes())`!
    const deref_int_ty = self.tctx.derefAll(recv.ty);
    if (deref_int_ty == typeck.TY_BOOL and args.len == 1 and
        (std.mem.eql(u8, meth_name, "then") or std.mem.eql(u8, meth_name, "then_some")))
    {
        const flag = try self.toScalar(try self.loadThroughRefs(recv));
        if (std.mem.eql(u8, meth_name, "then"))
            return self.lowerConditionalOption(flag, .{ .lazy = args[0] }, hint_ty);
        return self.lowerConditionalOption(flag, .{ .eager = args[0] }, hint_ty);
    }
    if (args.len == 0 and std.mem.eql(u8, meth_name, "try_into") and deref_int_ty < self.tctx.types.len) {
        if (self.tctx.isInt(recv.ty) and hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty) {
            const target = self.tctx.types.items(.a)[hint_ty];
            if (self.tctx.isInt(target)) return self.tryFromInteger(recv, target);
        }
        const tag = self.tctx.types.items(.tag)[deref_int_ty];
        if (recv.kind == .slice or tag == .array or tag == .vec_ty)
            return self.tryIntoArray(recv, try arrayConversionHint(self, call_node, hint_ty, recv.ty));
    }
    if (self.tctx.isFloat(deref_int_ty)) {
        if (try self.floatMethod(recv, deref_int_ty, meth_name, args)) |result| return result;
    }
    if (deref_int_ty != recv.ty and self.tctx.isInt(deref_int_ty)) {
        const loaded_int = try self.emitLoadTyped(try self.toScalar(recv), 0, deref_int_ty);
        if (try self.integerMethod(loaded_int, meth_name, args)) |result| return result;
    }

    if (args.len == 1 and std.mem.eql(u8, meth_name, "map") and
        deref_int_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_int_ty] == .array and
        !self.iterators.contains(recv.val))
        return self.lowerArrayTransform(recv, args[0], hint_ty);
    const retain_mut = std.mem.eql(u8, meth_name, "retain_mut");
    if (args.len == 1 and (retain_mut or std.mem.eql(u8, meth_name, "retain")) and deref_int_ty < self.tctx.types.len) {
        const tag = self.tctx.types.items(.tag)[deref_int_ty];
        if (tag == .vec_ty or (!retain_mut and (tag == .map_ty or tag == .set_ty))) {
            const base = try self.loadThroughRefs(recv);
            const key = self.tctx.types.items(.a)[deref_int_ty];
            const elem = if (tag == .map_ty) try self.tctx.internTuple(self.gpa, &.{ key, self.tctx.types.items(.b)[deref_int_ty] }) else key;
            // A deque retains its head and addresses both cursors in logical order.
            const seq = Val{
                .kind = .slice,
                .ty = deref_int_ty,
                .val = if (self.isDeque(deref_int_ty)) base.val else try self.b.load64(base.val, 0),
                .len = try self.b.load64(base.val, 8),
            };
            return self.compactSequence(seq, elem, base.val, .{ .retain = .{ .predicate = args[0], .mutable = retain_mut } });
        }
    }
    const dedup: ?SequenceComparison = if (args.len == 0 and std.mem.eql(u8, meth_name, "dedup"))
        .natural
    else if (args.len == 1 and std.mem.eql(u8, meth_name, "dedup_by_key"))
        .{ .key = args[0] }
    else if (args.len == 1 and std.mem.eql(u8, meth_name, "dedup_by"))
        .{ .comparator = args[0] }
    else
        null;
    const sort_order: ?SequenceComparison = if (args.len == 0 and (std.mem.eql(u8, meth_name, "sort") or std.mem.eql(u8, meth_name, "sort_unstable")))
        .natural
    else if (args.len == 1 and (std.mem.eql(u8, meth_name, "sort_by_key") or std.mem.eql(u8, meth_name, "sort_unstable_by_key")))
        .{ .key = args[0] }
    else if (args.len == 1 and (std.mem.eql(u8, meth_name, "sort_by") or std.mem.eql(u8, meth_name, "sort_unstable_by")))
        .{ .comparator = args[0] }
    else
        null;
    const sorted_search = Search.parse(meth_name, args.len);
    if (dedup != null or sort_order != null or sorted_search != null) {
        const base = self.tctx.derefAll(recv.ty);
        if (recv.kind == .slice or (base < self.tctx.types.len and
            (self.tctx.types.items(.tag)[base] == .vec_ty or self.tctx.types.items(.tag)[base] == .array)))
        {
            const seq = try self.coerceToByteSlice(recv);
            const elem = self.tctx.sliceElemType(seq.ty) orelse return error.UnsupportedConstruct;
            if (dedup) |comparison| {
                const is_vec = base < self.tctx.types.len and self.tctx.types.items(.tag)[base] == .vec_ty;
                return self.compactSequence(seq, elem, if (is_vec) recv.val else null, .{ .dedup = comparison });
            }
            if (sort_order) |order| return self.insertionSort(seq, elem, order);
            return self.searchSorted(seq, elem, sorted_search.?, args);
        }
    }
    if (recv.kind == .scalar and recv.ty == self.tctx.derefAll(recv.ty) and args.len == 1 and
        (std.mem.eql(u8, meth_name, "set_ip") or std.mem.eql(u8, meth_name, "set_port")))
    {
        const owner = @import("stdlib.zig").netOwner(self, recv.ty);
        if (owner == .SocketAddr or owner == .SocketAddrV4) {
            // A packed address must be written back after mutating either field.
            const slot = if (recv_lv) |lv| lv.ptr else try self.emitEntryAlloca(8, 8);
            if (recv_lv == null) try self.b.store64(slot, recv.val, 0);
            const result = try self.fsMethod(.{ .kind = .agg_ptr, .ty = recv.ty, .val = slot }, meth_name, args) orelse return error.UnsupportedConstruct;
            if (recv_lv == null) {
                if (self.lookupLocal(try self.localPathSym(recv_node))) |local| {
                    if (local.kind != .scalar_var) return error.UnsupportedConstruct;
                    try self.b.writeVar(local.slot_a, self.b.current_block, try self.b.load64(slot, 0));
                }
            }
            return result;
        }
    }
    if (try self.fsMethod(recv, meth_name, args)) |result| return result;
    if (self.isDeque(recv.ty)) {
        if (try self.dequeMethod(recv_node, recv, meth_name, args)) |result| return result;
    }
    if (try self.collectionMethod(recv_node, recv, meth_name, args)) |result| return result;
    var iterator_hint = hint_ty;
    if (std.mem.eql(u8, meth_name, "collect") or std.mem.eql(u8, meth_name, "sum") or std.mem.eql(u8, meth_name, "product")) {
        if (self.ast().method_turbofish.get(call_node)) |span| {
            const end = span[1] + @as(u32, @intFromBool(self.lexed().tokens.items(.tag)[span[1]] == .shr));
            const explicit = try self.resolveTypeSpan(span[0], end);
            if (explicit != typeck.TY_ERROR) iterator_hint = explicit;
        }
    }
    if (std.meta.stringToEnum(ReaderAdapterOp, meth_name) != null) {
        if (try self.readerMethod(recv, recv_lv, meth_name, args)) |value| return value;
    }
    if (try self.iteratorMethod(recv, meth_name, args, iterator_hint)) |result| return result;
    if (args.len == 0 and std.mem.eql(u8, meth_name, "by_ref")) {
        const ty = self.tctx.derefAll(recv.ty);
        if (self.tctx.structNameSym(ty)) |owner| {
            if (self.ws.interner.lookup("next")) |next| {
                if (self.iteratorNextMethod(ty) != null or self.lookupReceiverMethod(ty, owner, next) != null)
                    return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, ty, true), .val = recv.val };
            }
        }
    }
    const pointee = self.tctx.derefType(recv.ty);
    var dyn_ty = recv.ty;
    while (!self.tctx.isFatDyn(dyn_ty)) {
        switch (self.tctx.types.items(.tag)[dyn_ty]) {
            .ref_imm, .ref_mut, .box_ty => dyn_ty = self.tctx.derefType(dyn_ty),
            else => break,
        }
    }
    // An explicit final dereference leaves a bare dyn place represented
    // by the same two words. It must bypass the owner's forwarding impl.
    if (recv.kind == .dyn_obj and self.tctx.types.items(.tag)[recv.ty] == .dyn_trait)
        return self.emitDynCall(recv, meth_name, args);
    if (self.tctx.isFatDyn(dyn_ty)) {
        var dyn_recv = recv;
        while (dyn_recv.ty != dyn_ty)
            dyn_recv = try self.emitLoadTyped(dyn_recv.val, 0, self.tctx.derefType(dyn_recv.ty));
        if (self.tctx.types.items(.tag)[dyn_ty] == .box_ty) {
            const owner = if (self.tctx.types.items(.b)[dyn_ty] == 0) "Box" else "Arc";
            if (self.ws.interner.lookup(owner)) |symbol| {
                const name = try self.ws.interner.intern(self.gpa, meth_name);
                if (try self.builtinImplMethod(symbol, name, dyn_ty)) |method| {
                    if (self.takesReceiver(method.item))
                        return self.emitGenericItemCall(method.item, dyn_ty, dyn_recv, args, self.ast().method_turbofish.get(call_node), hint_ty);
                }
            }
        }
        const obj = try self.coerceToDynTrait(dyn_recv, dyn_ty);
        if (self.tctx.types.items(.tag)[dyn_ty] == .box_ty and args.len == 0 and
            (std.mem.eql(u8, meth_name, "as_ref") or std.mem.eql(u8, meth_name, "as_mut")))
        {
            const ref = try self.tctx.internRef(self.gpa, self.tctx.derefType(dyn_ty), std.mem.eql(u8, meth_name, "as_mut"));
            return self.coerceToDynTrait(obj, ref);
        }
        if (std.mem.eql(u8, meth_name, "read_to_string") or std.mem.eql(u8, meth_name, "read_to_end")) {
            if (try self.readerMethod(obj, null, meth_name, args)) |value| return value;
        }
        return self.emitDynCall(obj, meth_name, args);
    }

    const io_ty = self.tctx.derefAll(recv.ty);
    if (try self.readerMethod(recv, recv_lv, meth_name, args)) |value| return value;
    if (args.len == 0 and std.mem.eql(u8, meth_name, "is_terminal") and
        (self.outputStream(io_ty) or self.tctx.hostType(.Stdin) == io_ty or
            self.tctx.hostType(.StdinLock) == io_ty or self.tctx.hostType(.File) == io_ty))
    {
        const fd = try self.b.load64((try self.loadThroughRefs(recv)).val, 0);
        const result = try self.b.call(try self.helper(.fd_is_terminal), .u64, &.{fd});
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = result };
    }
    if (args.len == 0 and std.mem.eql(u8, meth_name, "lock")) {
        inline for (standard_streams) |stream| {
            if (self.tctx.hostType(stream.handle) == io_ty) return self.lockStream(recv, stream.guard);
        }
    }
    if (self.tctx.types.items(.tag)[io_ty] == .vec_ty and self.bufferElem(io_ty) == typeck.TY_U8) {
        if (args.len == 0 and std.mem.eql(u8, meth_name, "flush"))
            return self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
        if (args.len == 1 and std.mem.eql(u8, meth_name, "write_all")) {
            const bytes = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            return self.emitWriterAll(recv, try self.coerceToByteSlice(bytes), .bytes);
        }
    }
    if (isTcpStream(self, io_ty)) {
        const reading = args.len == 1 and std.mem.eql(u8, meth_name, "read");
        const writing = args.len == 1 and std.mem.eql(u8, meth_name, "write_all");
        if (reading or writing) {
            // The socket stores an i32 descriptor, while file helpers expect a full word.
            const fd = try @import("stdlib.zig").netWord(self, recv, io_ty);
            const file = try self.wrapFd(try self.tctx.internHost(self.gpa, self.ws, .File), fd);
            if (reading) return self.lowerFdRead(file, args[0], false);
            const bytes = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            return self.lowerWrite(file, try self.coerceToByteSlice(bytes));
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "flush"))
            return self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
    }
    if (args.len == 1 and std.mem.eql(u8, meth_name, "read") and self.readableFd(io_ty))
        return self.lowerFdRead(recv, args[0], false);
    if (self.tctx.io_sink == io_ty) {
        if (args.len == 1 and std.mem.eql(u8, meth_name, "write_all")) {
            const data = try self.coerceToByteSlice(try lowerArgument(self, args[0], typeck.TY_SLICE_U8) orelse return self.poisonVal());
            if (self.tctx.sliceElemType(data.ty) != typeck.TY_U8) return error.UnsupportedConstruct;
            return self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
        }
        if (args.len == 1 and std.mem.eql(u8, meth_name, "write")) {
            const data = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
            return self.ioOk(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = data.len });
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "flush"))
            return self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
    }
    if (self.fdWriter(io_ty)) {
        if (args.len == 1 and std.mem.eql(u8, meth_name, "write_all"))
            return self.lowerWrite(recv, try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())));
        if (args.len == 1 and std.mem.eql(u8, meth_name, "write")) {
            const data = try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
            const res = try self.lowerWrite(recv, data);
            const slot = try self.emitEntryAlloca(16, 8);
            const tag_v = try self.b.load64(res.val, 0);
            try self.b.store64(slot, tag_v, 0);
            const err_v = try self.b.load64(res.val, 8);
            const payload = try self.b.select(.u64, try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0)), data.len, err_v);
            try self.b.store64(slot, payload, 8);
            return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, try self.tctx.internIoError(self.gpa)), .val = slot };
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "flush")) {
            const slot = try self.emitEntryAlloca(16, 8);
            try self.b.store64(slot, try self.b.constU64(0), 0);
            return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa)), .val = slot };
        }
    }
    if (self.isArgs(io_ty)) {
        if (args.len == 0 and std.mem.eql(u8, meth_name, "count")) {
            const argc = try self.b.load64(recv.val, 0);
            const idx = try self.b.load64(recv.val, 16);
            const rem = try self.b.select(.u64, try self.b.cmp(.cmp_ult, idx, argc), try self.b.sub(argc, idx), try self.b.constU64(0));
            try self.b.store64(recv.val, argc, 16);
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = rem };
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "next")) return self.argsNext(recv);
        const skip = std.mem.eql(u8, meth_name, "skip");
        if (args.len == 1 and (skip or std.mem.eql(u8, meth_name, "nth"))) {
            const n = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            const argc = try self.b.load64(recv.val, 0);
            const idx = try self.b.load64(recv.val, 16);
            const remaining = try self.b.sub(argc, idx);
            const step = try self.b.select(.u64, try self.b.cmp(.cmp_ult, n, remaining), n, remaining);
            try self.b.store64(recv.val, try self.b.add(idx, step), 16);
            if (skip) return recv;
            return self.argsNext(recv);
        }
    }
    const bounds_method = (args.len == 0 and (std.mem.eql(u8, meth_name, "start_bound") or std.mem.eql(u8, meth_name, "end_bound"))) or
        (args.len == 1 and std.mem.eql(u8, meth_name, "contains"));
    if (bounds_method and io_ty < self.tctx.types.len and self.tctx.types.items(.tag)[io_ty] == .tuple and self.tctx.types.items(.b)[io_ty] == 2) {
        const first = self.tupleField(io_ty, 0).?;
        const second = self.tupleField(io_ty, 1).?;
        if (self.tctx.boundElem(first.ty)) |left| {
            if (self.tctx.boundElem(second.ty)) |right| {
                const elem = if (left == typeck.TY_ERROR) right else left;
                if (right != typeck.TY_ERROR and elem != right) return error.UnsupportedConstruct;
                const ptr = (try self.loadThroughRefs(recv)).val;
                if (args.len == 0 and std.mem.eql(u8, meth_name, "start_bound"))
                    return self.tupleBound(ptr, first, elem, null, true);
                if (args.len == 0 and std.mem.eql(u8, meth_name, "end_bound"))
                    return self.tupleBound(ptr, second, elem, null, false);
                const item = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
                const lo = try self.tupleBound(ptr, first, elem, item, true);
                const hi = try self.tupleBound(ptr, second, elem, item, false);
                return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.bitAnd(lo.val, hi.val) };
            }
        }
    }
    if (bounds_method and io_ty < self.tctx.types.len and self.tctx.types.items(.tag)[io_ty] == .range_ty) {
        const kind = self.tctx.rangeKind(io_ty);
        var elem = self.tctx.types.items(.a)[io_ty];
        const start = std.mem.eql(u8, meth_name, "start_bound");
        if (args.len == 0) {
            // Even Unbounded needs a concrete payload for the other match arms.
            if (kind == .full) {
                elem = try self.rangeBoundsTarget(recv_node, io_ty);
                if (elem == typeck.TY_ERROR) {
                    const payload_ty = self.tctx.boundElem(hint_ty) orelse return error.UnsupportedConstruct;
                    elem = self.tctx.derefType(payload_ty);
                    if (elem == payload_ty) return error.UnsupportedConstruct;
                }
            }
            const ref = try self.tctx.internRef(self.gpa, elem, false);
            if ((start and !kind.hasStart()) or (!start and !kind.hasEnd()))
                return self.emitBound(ref, .Unbounded, null);
            const ptr = (try self.loadThroughRefs(recv)).val;
            const address = if (start) ptr else try self.b.gep(ptr, try self.b.constU64(self.tctx.rangeStride(io_ty)), 1);
            const payload = Val{ .kind = .scalar, .ty = ref, .val = address };
            return self.emitBound(ref, if (start or kind.isInclusive()) .Included else .Excluded, payload);
        }
        {
            const ptr = (try self.loadThroughRefs(recv)).val;
            const item = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            var allowed = try self.b.constU64(1);
            if (kind.hasStart()) {
                const order = try self.compareKeys(try self.emitLoadTyped(ptr, 0, elem), item);
                allowed = try self.b.bitOr(order.less, order.equal);
            }
            if (kind.hasEnd()) {
                const order = try self.compareKeys(item, try self.emitLoadTyped(ptr, self.tctx.rangeStride(io_ty), elem));
                allowed = try self.b.bitAnd(allowed, if (kind.isInclusive()) try self.b.bitOr(order.less, order.equal) else order.less);
            }
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = allowed };
        }
    }
    if (args.len == 0 and io_ty < self.tctx.types.len and self.tctx.types.items(.tag)[io_ty] == .range_ty) {
        const kind = self.tctx.rangeKind(io_ty);
        const elem = self.tctx.types.items(.a)[io_ty];
        const first_endpoint = std.mem.eql(u8, meth_name, "start");
        if ((first_endpoint and kind.hasStart()) or (std.mem.eql(u8, meth_name, "end") and kind.hasEnd())) {
            const ptr = (try self.loadThroughRefs(recv)).val;
            return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, elem, false), .val = if (first_endpoint) ptr else try self.b.gep(ptr, try self.b.constU64(self.tctx.rangeStride(io_ty)), 1) };
        }
        if ((kind == .exclusive or kind == .from) and (self.tctx.isInt(elem) or elem == typeck.TY_CHAR)) {
            const ptr = (try self.loadThroughRefs(recv)).val;
            const one = try self.b.constU64(1);
            const zero = try self.b.constU64(0);
            const signed = self.tctx.isSigned(elem);
            const lt_op: Op = if (signed) .cmp_lt else .cmp_ult;
            if (std.mem.eql(u8, meth_name, "next")) {
                const lo = try self.b.load64(ptr, 0);
                if (kind == .from) {
                    try self.b.store64(ptr, try self.b.add(lo, one), 0);
                    return self.scalarOption(elem, lo, one);
                }
                const hi = try self.b.load64(ptr, self.tctx.rangeStride(io_ty));
                const ok = try self.b.cmp(lt_op, lo, hi);
                try self.b.store64(ptr, try self.b.select(.u64, ok, try self.b.add(lo, one), lo), 0);
                return self.scalarOption(elem, lo, ok);
            }
            if (kind == .exclusive) {
                const stride = self.tctx.rangeStride(io_ty);
                const lo = try self.b.load64(ptr, 0);
                const hi = try self.b.load64(ptr, stride);
                const ok = try self.b.cmp(lt_op, lo, hi);
                if (std.mem.eql(u8, meth_name, "next_back")) {
                    const prev = try self.b.sub(hi, one);
                    try self.b.store64(ptr, try self.b.select(.u64, ok, prev, hi), stride);
                    return self.scalarOption(elem, prev, ok);
                }
                if (std.mem.eql(u8, meth_name, "is_empty"))
                    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, ok, zero) };
                if (std.mem.eql(u8, meth_name, "len"))
                    return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.select(.u64, ok, try self.b.sub(hi, lo), zero) };
            }
        }
    }
    if (self.out.byte_matches_ty == io_ty and args.len == 0 and std.mem.eql(u8, meth_name, "count")) {
        const ptr = try self.b.load64(recv.val, 0);
        const needle = try self.b.load64(recv.val, 8);
        const len = try self.b.load64(recv.val, 16);
        const count = try self.b.call(try self.helper(.memchr_count), .u64, &.{ ptr, needle, len });
        return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = count };
    }
    const reverse = std.mem.eql(u8, meth_name, "rfind_byte");
    if (args.len == 1 and (reverse or std.mem.eql(u8, meth_name, "find_byte")) and
        (recv.kind == .slice or (io_ty < self.tctx.types.len and
            self.tctx.types.items(.tag)[io_ty] == .vec_ty and self.tctx.types.items(.a)[io_ty] == typeck.TY_U8)))
    {
        const bytes = try self.coerceToByteSlice(recv);
        const needle = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_U8) orelse return self.poisonVal()));
        return self.bytePosition(bytes, needle, reverse);
    }

    const unchecked = std.mem.eql(u8, meth_name, "get_unchecked") or std.mem.eql(u8, meth_name, "get_unchecked_mut");
    if ((unchecked or std.mem.eql(u8, meth_name, "get") or std.mem.eql(u8, meth_name, "get_mut")) and args.len == 1) {
        const base_ty = self.tctx.derefAll(recv.ty);
        if (recv.kind == .slice or (base_ty < self.tctx.types.len and switch (self.tctx.types.items(.tag)[base_ty]) {
            .array, .vec_ty, .string_ty => true,
            else => false,
        })) {
            const mutable = std.mem.endsWith(u8, meth_name, "_mut");
            return self.sliceAccess(recv, args[0], null, if (unchecked)
                (if (mutable) .unchecked_mut else .unchecked)
            else
                (if (mutable) .optional_mut else .optional));
        }
    }

    // Sequence methods shared across `&[T]` / `&mut [T]` / `[T; N]` / `Vec<T>` / `String` / `&str`:
    // `first`, `first_mut`, `last`, `last_mut`, `starts_with`, `ends_with`, `copy_from_slice`, `fill`, `to_vec`, `concat`
    {
        const base_ty = self.tctx.derefAll(recv.ty);
        const is_seq = recv.kind == .slice or (base_ty < self.tctx.types.len and switch (self.tctx.types.items(.tag)[base_ty]) {
            .array, .vec_ty, .string_ty => true,
            else => false,
        });
        if (is_seq) {
            const mutable_view = std.mem.eql(u8, meth_name, "as_mut");
            if (args.len == 0 and (mutable_view or std.mem.eql(u8, meth_name, "as_ref"))) {
                const base_tag = self.tctx.types.items(.tag)[base_ty];
                // A slice-tailed struct carries the same metadata, but its
                // AsRef/AsMut implementation determines what it borrows.
                if (!self.tctx.isDstRef(hint_ty) and (base_tag == .array or base_tag == .vec_ty or
                    (self.tctx.isFatSlice(recv.ty) and base_ty != typeck.TY_STR)))
                {
                    if (mutable_view) {
                        if (recv.ty == typeck.TY_SLICE_U8) return error.UnsupportedConstruct;
                        try self.requireMutablePath(initial.ty, base_ty);
                    }
                    var view = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                    const elem = self.tctx.sliceElemType(view.ty) orelse return error.UnsupportedConstruct;
                    view.ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), mutable_view);
                    return view;
                }
            }
            const mut_ptr = std.mem.eql(u8, meth_name, "as_mut_ptr");
            if (args.len == 0 and (mut_ptr or std.mem.eql(u8, meth_name, "as_ptr"))) {
                const view = try self.coerceToByteSlice(recv);
                const elem = self.tctx.sliceElemType(view.ty) orelse return error.UnsupportedConstruct;
                return .{ .kind = .scalar, .ty = try self.tctx.internPtr(self.gpa, elem, mut_ptr), .val = view.val };
            }
            // BStr is a transparent view of [u8]. Borrow the buffer without
            // copying or validating UTF-8, and retain its exact byte length.
            if (args.len == 0 and std.mem.eql(u8, meth_name, "as_bstr") and
                base_ty != typeck.TY_STR and self.tctx.types.items(.tag)[base_ty] != .string_ty)
            {
                const bytes = try self.coerceToByteSlice(recv);
                if (self.tctx.sliceElemType(bytes.ty) == typeck.TY_U8)
                    return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = bytes.val, .len = bytes.len };
            }
            if ((std.mem.eql(u8, meth_name, "first") or std.mem.eql(u8, meth_name, "first_mut")) and args.len == 0) {
                const sl = try self.coerceToByteSlice(recv);
                const elem_ty = self.tctx.sliceElemType(sl.ty) orelse typeck.TY_U8;
                const is_mut = std.mem.eql(u8, meth_name, "first_mut");
                const ref_elem_ty = try self.tctx.internRef(self.gpa, elem_ty, is_mut);
                const opt_ty = try self.tctx.internOption(self.gpa, ref_elem_ty);
                const has_any = try self.b.cmp(.cmp_ne, sl.len, try self.b.constU64(0));
                const slot = try self.emitEntryAlloca(16, 8);
                try self.b.store64(slot, has_any, 0);
                try self.b.store64(slot, sl.val, 8);
                return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
            }
            if ((std.mem.eql(u8, meth_name, "last") or std.mem.eql(u8, meth_name, "last_mut")) and args.len == 0) {
                const sl = try self.coerceToByteSlice(recv);
                const elem_ty = self.tctx.sliceElemType(sl.ty) orelse typeck.TY_U8;
                const elem_sz = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
                const is_mut = std.mem.eql(u8, meth_name, "last_mut");
                const ref_elem_ty = try self.tctx.internRef(self.gpa, elem_ty, is_mut);
                const opt_ty = try self.tctx.internOption(self.gpa, ref_elem_ty);
                const has_any = try self.b.cmp(.cmp_ne, sl.len, try self.b.constU64(0));
                const last_idx = try self.b.sub(sl.len, try self.b.constU64(1));
                const elem_ptr = try self.b.gep(sl.val, last_idx, elem_sz);
                const slot = try self.emitEntryAlloca(16, 8);
                try self.b.store64(slot, has_any, 0);
                try self.b.store64(slot, elem_ptr, 8);
                return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
            }
            const is_text = base_ty == typeck.TY_STR or (base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .string_ty);
            if (args.len == 0 and std.mem.eql(u8, meth_name, "is_ascii") and asciiBuffer(self, recv.ty))
                return scanBytes(self, try self.coerceToByteSlice(try self.loadThroughRefs(recv)), null);
            if (args.len == 2 and std.mem.eql(u8, meth_name, "replace_range") and self.tctx.types.items(.tag)[base_ty] == .string_ty) {
                try self.requireMutablePath(initial.ty, base_ty);
                const string = try self.loadThroughRefs(recv);
                const removed = try self.sliceAccess(string, args[0], null, .checked);
                return self.replaceVecRange(string, try self.coerceToByteSlice(string), removed, args[1], typeck.TY_VOID);
            }
            if (!is_text and args.len == 1 and std.mem.eql(u8, meth_name, "contains")) {
                const seq = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                const elem = self.tctx.sliceElemType(seq.ty) orelse return error.UnsupportedConstruct;
                const arg = (try lowerArgument(self, args[0], try self.tctx.internRef(self.gpa, elem, false)) orelse return self.poisonVal());
                // Generic equality peels thin borrows and preserves fat string views.
                return self.sequenceContains(seq, elem, arg);
            }
            const flatten_mut = std.mem.eql(u8, meth_name, "as_flattened_mut");
            if (!is_text and args.len == 0 and (flatten_mut or std.mem.eql(u8, meth_name, "as_flattened"))) {
                const rows = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                const row = self.tctx.sliceElemType(rows.ty) orelse return error.UnsupportedConstruct;
                if (self.tctx.types.items(.tag)[row] != .array) return error.UnsupportedConstruct;
                const flat = try self.tctx.internSlice(self.gpa, self.tctx.types.items(.a)[row]);
                return .{ .kind = .slice, .ty = try self.tctx.internRef(self.gpa, flat, flatten_mut), .val = rows.val, .len = try self.b.mul(rows.len, try self.b.constU64(self.tctx.types.items(.b)[row])) };
            }
            const backward = is_text and std.mem.eql(u8, meth_name, "rsplit_once");
            const split_once = backward or (is_text and std.mem.eql(u8, meth_name, "split_once"));
            const find_index = is_text and std.mem.eql(u8, meth_name, "find");
            const search = split_once or find_index or (is_text and std.mem.eql(u8, meth_name, "contains"));
            const strip_suffix = std.mem.eql(u8, meth_name, "strip_suffix");
            const strip = strip_suffix or std.mem.eql(u8, meth_name, "strip_prefix");
            const suffix = strip_suffix or std.mem.eql(u8, meth_name, "ends_with");
            if (args.len == 1 and (search or strip or suffix or std.mem.eql(u8, meth_name, "starts_with"))) {
                const sl = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                const elem = self.tctx.sliceElemType(sl.ty) orelse return error.UnsupportedConstruct;
                const view_ty = try self.tctx.internRef(self.gpa, if (is_text) typeck.TY_STR else try self.tctx.internSlice(self.gpa, elem), false);
                // The Unix separator predicate matches the same text as the char pattern '/'.
                const pattern_ast = self.ast();
                const pattern: Val = if (is_text and pattern_ast.nodes.items(.tag)[args[0]] == .expr_path and
                    self.stdPathMember(self.collectPathSegments(pattern_ast.nodes.items(.lhs)[args[0]], pattern_ast.nodes.items(.rhs)[args[0]])) == .is_separator)
                    .{ .kind = .scalar, .ty = typeck.TY_CHAR, .val = try self.b.constU64('/') }
                else
                    (try lowerArgument(self, args[0], if (is_text) typeck.TY_ERROR else view_ty) orelse return self.poisonVal());
                const pattern_ty = self.tctx.derefAll(pattern.ty);
                if (is_text and std.mem.eql(u8, meth_name, "contains") and pattern_ty < self.tctx.types.len and
                    (self.tctx.sliceElemType(pattern.ty) == typeck.TY_CHAR or
                        (self.tctx.types.items(.tag)[pattern_ty] == .array and self.bufferElem(pattern_ty) == typeck.TY_CHAR)))
                    return scanBytes(self, sl, try self.coerceToByteSlice(try self.loadThroughRefs(pattern)));
                if (is_text and pattern.ty != typeck.TY_CHAR and pattern_ty != typeck.TY_STR and
                    (pattern_ty >= self.tctx.types.len or self.tctx.types.items(.tag)[pattern_ty] != .string_ty))
                    return error.UnsupportedConstruct;
                const needle = if (is_text and pattern.ty == typeck.TY_CHAR)
                    try self.charBytes(try self.toScalar(pattern))
                else
                    try self.coerceToByteSlice(try self.loadThroughRefs(pattern));
                const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
                const zero = try self.b.constU64(0);
                const last = try self.b.sub(sl.len, needle.len);
                const compare = try self.b.createBlock();
                const done = try self.b.createBlock();
                const index = self.allocVarId();
                const matched = self.allocVarId();
                try self.b.writeVar(index, self.b.current_block, if (suffix or backward) last else zero);
                try self.b.writeVar(matched, self.b.current_block, zero);
                try self.b.branch(try self.b.cmp(.cmp_ule, needle.len, sl.len), compare, done);

                // The length guard also admits an empty window at the end.
                self.b.switchToBlock(compare);
                if (is_text and !backward and search and stride == 1) {
                    try self.b.sealBlock(compare);
                    const setup = try self.b.createBlock();
                    const scan = try self.b.createBlock();
                    const candidate = try self.b.createBlock();
                    const tail = try self.b.createBlock();
                    const advance = try self.b.createBlock();
                    const hit = try self.b.createBlock();
                    const one = try self.b.constU64(1);
                    try self.b.branch(try self.b.cmp(.cmp_eq, needle.len, zero), hit, setup);

                    self.b.switchToBlock(setup);
                    try self.b.sealBlock(setup);
                    const first = try self.b.load8(needle.val, 0);
                    const rest_len = try self.b.sub(needle.len, one);
                    const rest_ptr = try self.b.gep(needle.val, one, 1);
                    const limit = try self.b.add(last, one);
                    try self.b.jump(scan);

                    // Search only starts that leave enough bytes for the whole pattern.
                    self.b.switchToBlock(scan);
                    const start = try self.b.readVar(index, scan);
                    const count = try self.b.sub(limit, start);
                    const offset = try self.b.memchr(try self.b.gep(sl.val, start, 1), first, count);
                    try self.b.branch(try self.b.cmp(.cmp_ult, offset, count), candidate, done);

                    self.b.switchToBlock(candidate);
                    try self.b.sealBlock(candidate);
                    const at = try self.b.add(start, offset);
                    try self.b.writeVar(index, candidate, at);
                    try self.b.branch(try self.b.cmp(.cmp_eq, rest_len, zero), hit, tail);

                    self.b.switchToBlock(tail);
                    try self.b.sealBlock(tail);
                    const next = try self.b.add(at, one);
                    const same = try self.sequenceEq(
                        .{ .kind = .slice, .ty = sl.ty, .val = try self.b.gep(sl.val, next, 1), .len = rest_len },
                        .{ .kind = .slice, .ty = needle.ty, .val = rest_ptr, .len = rest_len },
                    );
                    try self.b.branch(same, hit, advance);
                    self.b.switchToBlock(advance);
                    try self.b.sealBlock(advance);
                    try self.b.writeVar(index, advance, next);
                    try self.b.branch(try self.b.cmp(.cmp_ult, next, limit), scan, done);
                    try self.b.sealBlock(scan);

                    self.b.switchToBlock(hit);
                    try self.b.sealBlock(hit);
                    try self.b.writeVar(matched, hit, one);
                    try self.b.jump(done);
                } else {
                    const i = try self.b.readVar(index, compare);
                    const ptr = try self.b.gep(sl.val, i, stride);
                    const same = try self.sequenceEq(.{ .kind = .slice, .ty = sl.ty, .val = ptr, .len = needle.len }, needle);
                    try self.b.writeVar(matched, self.b.current_block, same);
                    if (search) {
                        const advance = try self.b.createBlock();
                        try self.b.branch(same, done, advance);
                        self.b.switchToBlock(advance);
                        try self.b.sealBlock(advance);
                        try self.b.writeVar(index, advance, if (backward) try self.b.sub(i, try self.b.constU64(1)) else try self.b.add(i, try self.b.constU64(1)));
                        try self.b.branch(if (backward) try self.b.cmp(.cmp_ult, zero, i) else try self.b.cmp(.cmp_ult, i, last), compare, done);
                    } else {
                        try self.b.jump(done);
                    }
                    try self.b.sealBlock(compare);
                }
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
                const found = try self.b.readVar(matched, done);
                if (strip) {
                    const removed = try self.b.select(.u64, found, needle.len, zero);
                    const rest = try self.emitOptionSome(.{
                        .kind = .slice,
                        .ty = view_ty,
                        .val = if (suffix) sl.val else try self.b.gep(sl.val, removed, stride),
                        .len = try self.b.sub(sl.len, removed),
                    }, typeck.TY_ERROR);
                    try self.b.store64(rest.val, found, 0);
                    return rest;
                }
                if (split_once) {
                    const at = try self.b.select(.u64, found, try self.b.readVar(index, done), zero);
                    const after = try self.b.add(at, try self.b.select(.u64, found, needle.len, zero));
                    const pair = try self.tuplePair(.{ .kind = .slice, .ty = view_ty, .val = sl.val, .len = at }, .{ .kind = .slice, .ty = view_ty, .val = try self.b.gep(sl.val, after, 1), .len = try self.b.sub(sl.len, after) });
                    const opt = try self.emitOptionSome(pair, typeck.TY_ERROR);
                    try self.b.store64(opt.val, found, 0);
                    return opt;
                }
                if (!find_index) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = found };
                const slot = try self.emitEntryAlloca(16, 8);
                try self.b.store64(slot, found, 0);
                try self.b.store64(slot, try self.b.readVar(index, done), 8);
                return .{ .kind = .agg_ptr, .ty = try self.tctx.internOption(self.gpa, typeck.TY_USIZE), .val = slot };
            }
            const each_mut = std.mem.eql(u8, meth_name, "each_mut");
            if (args.len == 0 and (each_mut or std.mem.eql(u8, meth_name, "each_ref")) and self.tctx.types.items(.tag)[base_ty] == .array) {
                if (each_mut) try self.requireMutablePath(initial.ty, base_ty);
                return arrayEachRef(self, recv, base_ty, each_mut);
            }

            const as_chunks = std.mem.eql(u8, meth_name, "as_chunks");
            const last_chunk = std.mem.eql(u8, meth_name, "split_last_chunk");
            const chunked = as_chunks or last_chunk or std.mem.eql(u8, meth_name, "split_first_chunk");
            const first_mut = std.mem.eql(u8, meth_name, "split_first_mut");
            const last_mut = std.mem.eql(u8, meth_name, "split_last_mut");
            const split_last = last_chunk or last_mut or std.mem.eql(u8, meth_name, "split_last");
            if (!is_text and args.len == 0 and (chunked or split_last or first_mut or std.mem.eql(u8, meth_name, "split_first"))) {
                const sl = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                const elem = self.tctx.sliceElemType(sl.ty) orelse return error.UnsupportedConstruct;
                const stride = @max(self.tctx.layoutOf(elem).size, 1);
                const mutable = first_mut or last_mut;
                const n: u32 = if (chunked) blk: {
                    const span = self.ast().method_turbofish.get(call_node) orelse return error.UnsupportedConstruct;
                    break :blk std.math.cast(u32, self.evalConstArg(span[0], span[1]) orelse return error.UnsupportedConstruct) orelse return error.UnsupportedConstruct;
                } else 1;
                const width = try self.b.constU64(n);
                const item = if (chunked) try self.tctx.internArray(self.gpa, elem, n) else elem;
                const rest_ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), mutable);
                if (as_chunks) {
                    if (n == 0) return error.UnsupportedConstruct;
                    const chunks = try self.b.udiv(sl.len, width);
                    const rem = try self.b.urem(sl.len, width);
                    const rows_ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, item), false);
                    return self.tuplePair(
                        .{ .kind = .slice, .ty = rows_ty, .val = sl.val, .len = chunks },
                        .{ .kind = .slice, .ty = rest_ty, .val = try self.b.gep(sl.val, try self.b.sub(sl.len, rem), stride), .len = rem },
                    );
                }
                // Drop zero elements on None to keep both pointers in bounds.
                const present = try self.b.cmp(.cmp_ule, width, sl.len);
                const taken = try self.b.select(.u64, present, width, try self.b.constU64(0));
                const remaining = try self.b.sub(sl.len, taken);
                const pair = try self.tuplePair(.{
                    .kind = .scalar,
                    .ty = try self.tctx.internRef(self.gpa, item, mutable),
                    .val = if (split_last) try self.b.gep(sl.val, remaining, stride) else sl.val,
                }, .{
                    .kind = .slice,
                    .ty = rest_ty,
                    .val = if (split_last) sl.val else try self.b.gep(sl.val, taken, stride),
                    .len = remaining,
                });
                return self.emitTaggedOption(pair, pair.ty, present);
            }
            const checked_mut = std.mem.eql(u8, meth_name, "split_at_mut_checked");
            const split_mut = checked_mut or std.mem.eql(u8, meth_name, "split_at_mut");
            const checked = checked_mut or std.mem.eql(u8, meth_name, "split_at_checked");
            if (args.len == 1 and (!is_text or !split_mut) and (checked or split_mut or std.mem.eql(u8, meth_name, "split_at"))) {
                const sl = try self.coerceToByteSlice(try self.loadThroughRefs(recv));
                const index = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
                const valid = if (is_text) try self.stringBoundary(sl.val, sl.len, index) else try self.b.cmp(.cmp_ule, index, sl.len);
                if (!checked) try self.emitBoundsCheck(valid);
                const mid = if (checked) try self.b.select(.u64, valid, index, try self.b.constU64(0)) else index;
                const elem = if (is_text) typeck.TY_U8 else self.tctx.sliceElemType(sl.ty) orelse return error.UnsupportedConstruct;
                const ty = try self.tctx.internRef(self.gpa, if (is_text) typeck.TY_STR else try self.tctx.internSlice(self.gpa, elem), split_mut);
                const right = try self.b.gep(sl.val, mid, @max(self.tctx.layoutOf(elem).size, 1));
                const pair = try self.tuplePair(
                    .{ .kind = .slice, .ty = ty, .val = sl.val, .len = mid },
                    .{ .kind = .slice, .ty = ty, .val = right, .len = try self.b.sub(sl.len, mid) },
                );
                if (checked) return self.emitTaggedOption(pair, pair.ty, valid);
                return pair;
            }
            const within = !is_text and args.len == 2 and std.mem.eql(u8, meth_name, "copy_within");
            const splice = args.len == 2 and std.mem.eql(u8, meth_name, "splice");
            const drain = (splice or (args.len == 1 and std.mem.eql(u8, meth_name, "drain"))) and
                base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .vec_ty;
            if (drain or within or (std.mem.eql(u8, meth_name, "copy_from_slice") and args.len == 1)) {
                const dst = try self.coerceToByteSlice(recv);
                const src_sl = if (within or drain)
                    try self.sliceAccess(dst, args[0], null, .checked)
                else
                    try self.coerceToByteSlice((try lowerArgument(self, args[0], dst.ty) orelse return self.poisonVal()));
                if (src_sl.kind != .slice) return error.UnsupportedConstruct;
                const elem_ty = self.tctx.sliceElemType(dst.ty) orelse typeck.TY_U8;
                const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
                if (drain) return self.replaceVecRange(.{ .kind = .agg_ptr, .ty = base_ty, .val = recv.val }, dst, src_sl, if (splice) args[1] else null, hint_ty);
                var dest = dst.val;
                var backwards: ?ValueId = null;
                if (within) {
                    const offset = try self.toScalar((try lowerArgument(self, args[1], typeck.TY_USIZE) orelse return self.poisonVal()));
                    try self.emitBoundsCheck(try self.b.cmp(.cmp_ule, offset, try self.b.sub(dst.len, src_sl.len)));
                    dest = try self.b.gep(dst.val, offset, stride);
                    backwards = try self.b.cmp(.cmp_ult, src_sl.val, dest);
                } else {
                    try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, dst.len, src_sl.len));
                }
                try self.moveBytes(dest, src_sl.val, try self.b.mul(src_sl.len, try self.b.constU64(stride)), backwards);
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            if (!is_text and args.len == 2 and std.mem.eql(u8, meth_name, "swap")) {
                const dst = try self.coerceToByteSlice(recv);
                const elem = self.tctx.sliceElemType(dst.ty) orelse return error.UnsupportedConstruct;
                const idx_a = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
                const idx_b = try self.toScalar((try lowerArgument(self, args[1], typeck.TY_USIZE) orelse return self.poisonVal()));
                try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, idx_a, dst.len));
                try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, idx_b, dst.len));
                const layout = self.tctx.layoutOf(elem);
                if (layout.size != 0) {
                    const tmp = try self.emitEntryAlloca(layout.size, layout.@"align");
                    const pa = try self.b.gep(dst.val, idx_a, layout.size);
                    const pb = try self.b.gep(dst.val, idx_b, layout.size);
                    try self.emitCopyBytes(tmp, pa, layout.size);
                    try self.emitCopyBytes(pa, pb, layout.size);
                    try self.emitCopyBytes(pb, tmp, layout.size);
                }
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            if (!is_text and args.len == 0 and std.mem.eql(u8, meth_name, "reverse")) {
                const dst = try self.coerceToByteSlice(recv);
                const elem = self.tctx.sliceElemType(dst.ty) orelse return error.UnsupportedConstruct;
                const layout = self.tctx.layoutOf(elem);
                if (layout.size == 0) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
                const tmp = try self.emitEntryAlloca(layout.size, layout.@"align");
                const one = try self.b.constU64(1);
                const hdr = try self.b.createBlock();
                const body = try self.b.createBlock();
                const done = try self.b.createBlock();
                const lo_var = self.allocVarId();
                const hi_var = self.allocVarId();
                try self.b.writeVar(lo_var, self.b.current_block, try self.b.constU64(0));
                try self.b.writeVar(hi_var, self.b.current_block, dst.len);
                try self.b.jump(hdr);
                self.b.switchToBlock(hdr);
                const lo = try self.b.readVar(lo_var, hdr);
                const hi = try self.b.readVar(hi_var, hdr);
                const next_lo = try self.b.add(lo, one);
                try self.b.branch(try self.b.cmp(.cmp_ult, next_lo, hi), body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const next_hi = try self.b.sub(hi, one);
                const left = try self.b.gep(dst.val, lo, layout.size);
                const right = try self.b.gep(dst.val, next_hi, layout.size);
                try self.emitCopyBytes(tmp, left, layout.size);
                try self.emitCopyBytes(left, right, layout.size);
                try self.emitCopyBytes(right, tmp, layout.size);
                try self.b.writeVar(lo_var, body, next_lo);
                try self.b.writeVar(hi_var, body, next_hi);
                try self.b.jump(hdr);
                try self.b.sealBlock(hdr);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            const fill_with = std.mem.eql(u8, meth_name, "fill_with");
            if (!is_text and args.len == 1 and (fill_with or std.mem.eql(u8, meth_name, "fill"))) {
                const dst = try self.coerceToByteSlice(recv);
                const elem_ty = self.tctx.sliceElemType(dst.ty) orelse return error.UnsupportedConstruct;
                if (fill_with) {
                    try self.fillRange(dst.val, elem_ty, try self.b.constU64(0), dst.len, .{ .generator = args[0] }, null);
                } else {
                    const value = try self.coercePair((try lowerArgument(self, args[0], elem_ty) orelse return self.poisonVal()), elem_ty);
                    try self.fillSlice(dst, elem_ty, if (value.kind == .agg_ptr) try self.emitSnapshot(value.val, elem_ty) else value);
                }
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            }
            if (std.mem.eql(u8, meth_name, "to_vec") and args.len == 0) {
                const sl = try self.coerceToByteSlice(recv);
                const elem_ty = self.tctx.sliceElemType(sl.ty) orelse typeck.TY_U8;
                const vec = try self.newVec(elem_ty);
                try self.extendVec(vec, sl);
                return vec;
            }
            if (std.mem.eql(u8, meth_name, "concat") and args.len == 0) {
                const outer = try self.coerceToByteSlice(recv);
                const inner_ty = self.tctx.sliceElemType(outer.ty) orelse typeck.TY_SLICE_U8;
                const inner_base = self.tctx.derefAll(inner_ty);
                const concat_str = inner_base == typeck.TY_STR or
                    (inner_base < self.tctx.types.len and self.tctx.types.items(.tag)[inner_base] == .string_ty);
                const elem_ty = self.tctx.sliceElemType(inner_ty) orelse typeck.TY_U8;
                const outer_stride = @max(@as(u32, 1), self.tctx.layoutOf(inner_ty).size);
                const vec = if (concat_str)
                    try self.newBuffer(try self.tctx.internString(self.gpa))
                else
                    try self.newVec(elem_ty);
                const hdr = try self.b.createBlock();
                const body = try self.b.createBlock();
                const done = try self.b.createBlock();
                const iv = self.allocVarId();
                try self.b.writeVar(iv, self.b.current_block, try self.b.constU64(0));
                try self.b.jump(hdr);
                self.b.switchToBlock(hdr);
                const cur = try self.b.readVar(iv, hdr);
                try self.b.branch(try self.b.cmp(.cmp_ult, cur, outer.len), body, done);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const inner_val = try self.emitLoadTyped(try self.b.gep(outer.val, cur, outer_stride), 0, inner_ty);
                try self.extendVec(vec, inner_val);
                try self.b.writeVar(iv, self.b.current_block, try self.b.add(cur, try self.b.constU64(1)));
                try self.b.jump(hdr);
                try self.b.sealBlock(hdr);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
                return vec;
            }
        }
    }

    // 1. Built-in slice / `&str` methods: `.len()`, `.is_empty()`, `.as_bytes()`, `.get(i)`, `.last()`, `.parse::<u32>()`.
    // Borrowed OsStr uses the str view and exposes its Unix bytes unchanged.
    const as_bytes = args.len == 0 and (std.mem.eql(u8, meth_name, "as_bytes") or
        (self.tctx.derefAll(recv.ty) == typeck.TY_STR and std.mem.eql(u8, meth_name, "as_encoded_bytes")));
    if (recv.kind == .scalar and self.tctx.isFatSlice(pointee) and args.len == 0 and
        (std.mem.eql(u8, meth_name, "len") or as_bytes))
        recv = try self.emitLoadTyped(recv.val, 0, pointee);
    if (recv.kind == .slice) {
        if (std.mem.eql(u8, meth_name, "len")) {
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = recv.len };
        }
        if (std.mem.eql(u8, meth_name, "is_empty")) {
            const z = try self.b.constU64(0);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, recv.len, z) };
        }
        if (as_bytes) {
            return .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = recv.val, .len = recv.len };
        }
        if (std.mem.eql(u8, meth_name, "last") and args.len == 0) {
            const elem_ty = self.tctx.sliceElemType(recv.ty) orelse typeck.TY_U8;
            const elem_sz = @max(@as(u32, 1), self.tctx.layoutOf(elem_ty).size);
            const ref_elem_ty = try self.tctx.internRef(self.gpa, elem_ty, false);
            const opt_ty = try self.tctx.internOption(self.gpa, ref_elem_ty);
            const z = try self.b.constU64(0);
            const one = try self.b.constU64(1);
            const has_any = try self.b.cmp(.cmp_ne, recv.len, z);
            const last_idx = try self.b.sub(recv.len, one);
            const elem_ptr = try self.b.gep(recv.val, last_idx, elem_sz);
            const slot = try self.emitEntryAlloca(16, 8);
            try self.b.store64(slot, has_any, 0);
            try self.b.store64(slot, elem_ptr, 8);
            return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
        }
    }

    // 2. Integer methods: `.checked_add(rhs)` -> `Option<T>`!
    if (self.tctx.isInt(recv.ty) and std.mem.eql(u8, meth_name, "checked_add") and args.len == 1) {
        const a_v = try self.toScalar(recv);
        const b_v = try self.toScalar((try lowerArgument(self, args[0], recv.ty) orelse return self.poisonVal()));
        const sum = try self.b.add(a_v, b_v);
        const no_wrap = try self.b.cmp(.cmp_ule, a_v, sum);
        const opt_ty = try self.tctx.internOption(self.gpa, recv.ty);
        const slot = try self.emitEntryAlloca(16, 8);
        try self.b.store64(slot, no_wrap, 0);
        try self.b.store64(slot, sum, 8);
        return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
    }

    const deref_ty = self.tctx.derefAll(recv.ty);
    const string = deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .string_ty;
    const text = string or deref_ty == typeck.TY_STR;
    const lower_ascii = std.mem.eql(u8, meth_name, "to_ascii_lowercase");
    if (args.len == 0 and (lower_ascii or std.mem.eql(u8, meth_name, "to_ascii_uppercase") or
        (text and std.mem.eql(u8, meth_name, "to_uppercase"))) and asciiBuffer(self, recv.ty))
        return asciiBytes(self, recv, lower_ascii, null, text);
    if (args.len == 1 and std.mem.eql(u8, meth_name, "eq_ignore_ascii_case") and asciiBuffer(self, recv.ty)) {
        const rhs = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
        if (!asciiBuffer(self, rhs.ty)) return error.UnsupportedConstruct;
        return asciiBytes(self, recv, true, try self.coerceToByteSlice(rhs), text);
    }
    if (deref_ty == typeck.TY_STR and args.len == 0 and std.mem.eql(u8, meth_name, "as_ref") and (hint_ty == typeck.TY_ERROR or self.tctx.derefAll(hint_ty) == typeck.TY_STR)) return self.loadThroughRefs(recv);
    if (deref_ty == typeck.TY_CHAR and args.len == 1 and
        (std.mem.eql(u8, meth_name, "is_digit") or std.mem.eql(u8, meth_name, "to_digit")))
    {
        const ch = try self.loadThroughRefs(recv);
        const radix = (try lowerArgument(self, args[0], typeck.TY_U32) orelse return self.poisonVal());
        if (radix.ty != typeck.TY_U32) return error.UnsupportedConstruct;
        try self.emitBoundsCheck(try self.scalarRange(radix.val, 2, 36));
        const digit = try self.radixDigit(ch.val, radix.val);
        const valid = try self.b.cmp(.cmp_ult, digit, radix.val);
        if (std.mem.eql(u8, meth_name, "to_digit"))
            return self.scalarOption(typeck.TY_U32, digit, valid);
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = valid };
    }
    if (string or deref_ty == typeck.TY_STR) {
        if (args.len == 0 and (std.mem.eql(u8, meth_name, "chars") or std.mem.eql(u8, meth_name, "char_indices"))) {
            const sl = try self.coerceToByteSlice(recv);
            const out = try self.emitEntryAlloca(24, 8);
            try self.b.store64(out, sl.val, 0);
            try self.b.store64(out, sl.len, 8);
            try self.b.store64(out, try self.b.constU64(0), 16);
            const cursor_ty = if (std.mem.eql(u8, meth_name, "char_indices"))
                try self.tctx.internCharIndices(self.gpa, self.ws)
            else
                try self.tctx.internChars(self.gpa, self.ws);
            return .{ .kind = .agg_ptr, .ty = cursor_ty, .val = out };
        }
        if (args.len == 0 and std.mem.eql(u8, meth_name, "to_lowercase"))
            return self.transformBytes(.lowercase, recv);
    }
    if (args.len == 1 and std.mem.eql(u8, meth_name, "repeat") and
        (text or recv.kind == .slice or (deref_ty < self.tctx.types.len and
            (self.tctx.types.items(.tag)[deref_ty] == .array or self.tctx.types.items(.tag)[deref_ty] == .vec_ty))))
    {
        const sl = try self.coerceToByteSlice(recv);
        const elem = if (text) typeck.TY_U8 else self.tctx.sliceElemType(sl.ty) orelse return error.UnsupportedConstruct;
        const n = try self.toScalar(try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal());
        const out = try self.emitEntryAlloca(24, 8);
        // The repeat helper checks allocation overflow and counts bytes. Vec headers count elements.
        const stride = try self.b.constU64(@max(1, self.tctx.layoutOf(elem).size));
        const bytes = try self.b.mul(sl.len, stride);
        _ = try self.b.call(try self.helper(.repeat), .void, &.{ out, sl.val, bytes, n });
        if (!text) {
            try self.b.store64(out, try self.b.mul(sl.len, n), 8);
            try self.b.store64(out, try self.b.udiv(try self.b.load64(out, 16), stride), 16);
        }
        const ty = if (text) try self.tctx.internString(self.gpa) else try self.tctx.internVec(self.gpa, elem);
        return .{ .kind = .agg_ptr, .ty = ty, .val = out };
    }
    if (args.len == 0 and std.mem.eql(u8, meth_name, "borrow")) {
        if (recv.kind == .slice or deref_ty != recv.ty) return recv;
        if (recv_lv) |lv| return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, lv.ty, false), .val = lv.ptr };
        return self.referenceValue(recv, false);
    }
    const mutable_slice = std.mem.eql(u8, meth_name, "as_mut_slice");
    if (args.len == 0 and (mutable_slice or std.mem.eql(u8, meth_name, "as_slice")) and
        (recv.kind == .slice or string or (deref_ty < self.tctx.types.len and
            (self.tctx.types.items(.tag)[deref_ty] == .array or self.tctx.types.items(.tag)[deref_ty] == .vec_ty))))
    {
        var view = try self.coerceToByteSlice(recv);
        const elem = self.tctx.sliceElemType(view.ty) orelse return error.UnsupportedConstruct;
        view.ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), mutable_slice);
        return view;
    }
    if (string or deref_ty == typeck.TY_STR) {
        const whitespace = args.len == 0;
        const both = std.mem.eql(u8, meth_name, if (whitespace) "trim" else "trim_matches");
        const left = both or std.mem.eql(u8, meth_name, if (whitespace) "trim_start" else "trim_start_matches");
        const right = both or std.mem.eql(u8, meth_name, if (whitespace) "trim_end" else "trim_end_matches");
        if (args.len <= 1 and (left or right)) {
            var view = try self.coerceToByteSlice(recv);
            view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
            const pattern = if (whitespace) null else (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            if (pattern) |arg| {
                if (arg.ty != typeck.TY_CHAR) {
                    const ty = self.tctx.derefAll(arg.ty);
                    if (ty >= self.tctx.types.len) return error.UnsupportedConstruct;
                    const tag = self.tctx.types.items(.tag)[ty];
                    const pat: TrimPattern = if (ty == typeck.TY_STR or tag == .string_ty)
                        .{ .substring = try self.coerceToByteSlice(arg) }
                    else if (self.tctx.sliceElemType(arg.ty) == typeck.TY_CHAR or (tag == .array and self.bufferElem(ty) == typeck.TY_CHAR))
                        .{ .chars = try self.coerceToByteSlice(arg) }
                    else if (tag == .closure_ty)
                        .{ .predicate = arg }
                    else
                        return error.UnsupportedConstruct;
                    if (left) try self.trimPattern(&view, pat, false);
                    if (right) try self.trimPattern(&view, pat, true);
                    return view;
                }
            }
            const boundary = try self.helper(.str_boundary);
            const ch = if (pattern) |arg| try self.toScalar(arg) else try self.b.constU64(0);
            if (left) {
                const offset = try self.b.call(boundary, .u64, &.{ view.val, view.len, try self.b.constU64(if (whitespace) 0 else 3), ch });
                view.val = try self.b.add(view.val, offset);
                view.len = try self.b.sub(view.len, offset);
            }
            if (right) view.len = try self.b.call(boundary, .u64, &.{ view.val, view.len, try self.b.constU64(if (whitespace) 2 else 4), ch });
            return view;
        }
        if (args.len == 2 and std.mem.eql(u8, meth_name, "replace")) {
            const source = try self.coerceToByteSlice(recv);
            const pattern = (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            const pat = if (pattern.ty == typeck.TY_CHAR)
                try self.charBytes(try self.toScalar(pattern))
            else
                try self.coerceToByteSlice(pattern);
            const repl = try self.coerceToByteSlice((try lowerArgument(self, args[1], typeck.TY_ERROR) orelse return self.poisonVal()));
            const out = try self.emitEntryAlloca(24, 8);
            _ = try self.b.call(try self.helper(.replace_str), .void, &.{ out, source.val, source.len, pat.val, pat.len, repl.val, repl.len });
            return .{ .kind = .agg_ptr, .ty = try self.tctx.internString(self.gpa), .val = out };
        }
    }
    if (args.len == 1 and std.mem.eql(u8, meth_name, "join") and deref_ty < self.tctx.types.len) {
        const tag = self.tctx.types.items(.tag)[deref_ty];
        const elem = if (tag == .vec_ty or tag == .array) self.bufferElem(deref_ty) else self.tctx.sliceElemType(recv.ty) orelse typeck.TY_ERROR;
        if (elem == try self.tctx.internString(self.gpa) or elem == try self.tctx.internRef(self.gpa, typeck.TY_STR, false))
            return self.joinStrings(recv, elem, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
    }
    if (args.len == 0 and std.mem.eql(u8, meth_name, "escape_bytes")) return self.transformBytes(.bstr_escape, recv);
    if (args.len == 0 and (string or recv.kind == .slice)) {
        const owned = std.mem.eql(u8, meth_name, "to_owned");
        if ((string or deref_ty == typeck.TY_STR) and (owned or std.mem.eql(u8, meth_name, "to_string")))
            return self.copyBuffer(try self.tctx.internString(self.gpa), recv);
        if (owned) {
            const elem = self.tctx.sliceElemType(recv.ty) orelse return error.UnsupportedConstruct;
            return self.copyBuffer(try self.tctx.internVec(self.gpa, elem), recv);
        }
    }
    if (string or (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .vec_ty and !self.isDeque(deref_ty))) {
        const elem = self.bufferElem(deref_ty);
        if (args.len == 0 and std.mem.eql(u8, meth_name, if (string) "into_boxed_str" else "into_boxed_slice"))
            return self.boxSlice(recv, "Box", typeck.TY_ERROR);
        if (!string and args.len == 2 and self.tctx.types.items(.b)[deref_ty] == 0 and
            (std.mem.eql(u8, meth_name, "resize") or std.mem.eql(u8, meth_name, "resize_with")))
        {
            const n = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            const seed: ?Val = if (std.mem.eql(u8, meth_name, "resize")) (try lowerArgument(self, args[1], elem) orelse return self.poisonVal()) else null;
            const inferred = if (seed) |value| value.ty else elem;
            const dest = if (self.refinesVecElem(elem, inferred)) try self.inferVecReceiver(recv_node, recv, inferred) else recv;
            const item_ty = self.bufferElem(self.tctx.derefAll(dest.ty));
            if (item_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
            try self.resizeVec(dest, item_ty, n, args[1], seed);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (!string and args.len == 2 and std.mem.eql(u8, meth_name, "insert")) {
            const idx = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            const input = (try lowerArgument(self, args[1], elem) orelse return self.poisonVal());
            const vec = if (self.refinesVecElem(elem, input.ty)) try self.inferVecReceiver(recv_node, recv, input.ty) else recv;
            const item_ty = self.bufferElem(self.tctx.derefAll(vec.ty));
            if (item_ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
            const len = try self.b.load64(vec.val, 8);
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ule, idx, len));
            // Both reallocation and shifting can invalidate an argument borrowed from this Vec.
            const value = if (input.kind == .agg_ptr) try self.emitSnapshot(input.val, item_ty) else input;
            const one = try self.b.constU64(1);
            const stride = try self.reserveVec(vec, item_ty, one);
            const gap = try self.b.gep(try self.b.load64(vec.val, 0), idx, @max(1, self.tctx.layoutOf(item_ty).size));
            const tail_bytes = try self.b.mul(try self.b.sub(len, idx), stride);
            try self.moveBytes(try self.b.add(gap, stride), gap, tail_bytes, one);
            try self.emitStoreTyped(gap, 0, item_ty, value);
            try self.b.store64(vec.val, try self.b.add(len, one), 8);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (std.mem.eql(u8, meth_name, "push") and args.len == 1) {
            const value = (try lowerArgument(self, args[0], elem) orelse return self.poisonVal());
            if (!string and self.refinesVecElem(elem, value.ty)) {
                try self.pushVec(try self.inferVecReceiver(recv_node, recv, value.ty), value);
            } else if (string and (value.kind == .slice or self.tctx.derefAll(value.ty) == deref_ty)) {
                try self.pathPush(.{ .kind = .agg_ptr, .val = recv.val, .ty = deref_ty }, value);
            } else if (string and value.ty != typeck.TY_U8) {
                try self.pushChar(recv, try self.toScalar(value));
            } else try self.pushVec(recv, value);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (!string and args.len == 1 and std.mem.eql(u8, meth_name, "append")) {
            const other = (try lowerArgument(self, args[0], try self.tctx.internRef(self.gpa, deref_ty, true)) orelse return self.poisonVal());
            const other_ty = self.tctx.derefAll(other.ty);
            if (self.tctx.types.items(.tag)[other_ty] != .vec_ty) return error.UnsupportedConstruct;
            const source_elem = self.bufferElem(other_ty);
            const dest = if (self.refinesVecElem(elem, source_elem)) try self.inferVecReceiver(recv_node, recv, source_elem) else recv;
            if (self.bufferElem(dest.ty) != source_elem) return error.UnsupportedConstruct;
            try self.extendBuffer(dest, .{ .kind = .agg_ptr, .ty = other_ty, .val = other.val }, .move);
            try self.b.store64(other.val, try self.b.constU64(0), 8);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        const try_exact = std.mem.eql(u8, meth_name, "try_reserve_exact");
        const try_reserve = std.mem.eql(u8, meth_name, "try_reserve");
        const exact = try_exact or std.mem.eql(u8, meth_name, "reserve_exact");
        const reserve = try_reserve or std.mem.eql(u8, meth_name, "reserve");
        if ((args.len == 1 and (exact or reserve or std.mem.eql(u8, meth_name, "shrink_to"))) or
            (args.len == 0 and std.mem.eql(u8, meth_name, "shrink_to_fit")))
        {
            const amount = if (args.len == 0) try self.b.constU64(0) else try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            if (elem == typeck.TY_ERROR) {
                if (reserve or exact) {
                    const i = self.localIndex(try self.localPathSym(recv_node)) orelse return error.UnsupportedConstruct;
                    if (self.locals.items[i].pending_stride != null) return error.UnsupportedConstruct;
                    self.locals.items[i].pending_stride = .{ .reserve = try self.reserveVec(recv, elem, amount) };
                }
            } else if (reserve) {
                _ = try self.reserveVec(recv, elem, amount);
            } else try self.changeVecCapacity(recv, amount, exact);
            if (try_exact or try_reserve) {
                const result = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty and self.tctx.types.items(.a)[hint_ty] == typeck.TY_VOID)
                    hint_ty
                else
                    try self.tctx.internResult(self.gpa, typeck.TY_VOID, typeck.TY_VOID);
                return self.emitResultOk(.{ .kind = .void_val, .ty = typeck.TY_VOID }, result);
            }
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if ((std.mem.eql(u8, meth_name, "extend_from_slice") or std.mem.eql(u8, meth_name, "push_str")) and args.len == 1) {
            const source = if (elem == typeck.TY_ERROR)
                (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())
            else
                (try lowerArgument(self, args[0], try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, elem), false)) orelse return self.poisonVal());
            if (elem == typeck.TY_ERROR) {
                const slice = try self.coerceToByteSlice(source);
                const inferred = self.tctx.sliceElemType(slice.ty) orelse return error.UnsupportedConstruct;
                try self.extendVec(try self.inferVecReceiver(recv_node, recv, inferred), slice);
            } else {
                try self.extendVec(recv, source);
            }
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (std.mem.eql(u8, meth_name, "len")) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(recv.val, 8) };
        if (args.len == 0 and std.mem.eql(u8, meth_name, "capacity")) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(recv.val, 16) };
        if (std.mem.eql(u8, meth_name, "is_empty")) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, try self.b.load64(recv.val, 8), try self.b.constU64(0)) };
        if (std.mem.eql(u8, meth_name, "as_bytes")) return self.coerceToByteSlice(recv);
        if (std.mem.eql(u8, meth_name, "pop") and args.len == 0) {
            const len = try self.b.load64(recv.val, 8);
            const opt_ty = try self.tctx.internOption(self.gpa, elem);
            const layout = self.tctx.layoutOf(opt_ty);
            const slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            const has = try self.b.cmp(.cmp_ne, len, try self.b.constU64(0));
            try self.b.store64(slot, has, 0);
            const some_blk = try self.b.createBlock();
            const done_blk = try self.b.createBlock();
            try self.b.branch(has, some_blk, done_blk);
            self.b.switchToBlock(some_blk);
            try self.b.sealBlock(some_blk);
            const new_len = try self.b.sub(len, try self.b.constU64(1));
            try self.b.store64(recv.val, new_len, 8);
            const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
            const elem_v = try self.emitLoadTyped(try self.b.gep(try self.b.load64(recv.val, 0), new_len, stride), 0, elem);
            try self.emitStoreTyped(slot, 8, elem, elem_v);
            try self.b.jump(done_blk);
            self.b.switchToBlock(done_blk);
            try self.b.sealBlock(done_blk);
            return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
        }
        if (!string and args.len == 1 and (std.mem.eql(u8, meth_name, "remove") or std.mem.eql(u8, meth_name, "swap_remove"))) {
            const is_swap_rm = std.mem.eql(u8, meth_name, "swap_remove");
            const idx = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            const len = try self.b.load64(recv.val, 8);
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ult, idx, len));
            const data = try self.b.load64(recv.val, 0);
            const stride = @max(@as(u32, 1), self.tctx.layoutOf(elem).size);
            const removed = try self.emitSnapshot(try self.b.gep(data, idx, stride), elem);
            const new_len = try self.b.sub(len, try self.b.constU64(1));
            if (is_swap_rm) {
                const move_blk = try self.b.createBlock();
                const done_blk = try self.b.createBlock();
                try self.b.branch(try self.b.cmp(.cmp_ult, idx, new_len), move_blk, done_blk);
                self.b.switchToBlock(move_blk);
                try self.b.sealBlock(move_blk);
                try self.emitCopyBytes(try self.b.gep(data, idx, stride), try self.b.gep(data, new_len, stride), stride);
                try self.b.jump(done_blk);
                self.b.switchToBlock(done_blk);
                try self.b.sealBlock(done_blk);
            } else {
                const hdr = try self.b.createBlock();
                const body = try self.b.createBlock();
                const done_blk = try self.b.createBlock();
                const iv = self.allocVarId();
                try self.b.writeVar(iv, self.b.current_block, idx);
                try self.b.jump(hdr);
                self.b.switchToBlock(hdr);
                const cur = try self.b.readVar(iv, hdr);
                try self.b.branch(try self.b.cmp(.cmp_ult, cur, new_len), body, done_blk);
                self.b.switchToBlock(body);
                try self.b.sealBlock(body);
                const next_i = try self.b.add(cur, try self.b.constU64(1));
                try self.emitCopyBytes(try self.b.gep(data, cur, stride), try self.b.gep(data, next_i, stride), stride);
                try self.b.writeVar(iv, body, next_i);
                try self.b.jump(hdr);
                try self.b.sealBlock(hdr);
                self.b.switchToBlock(done_blk);
                try self.b.sealBlock(done_blk);
            }
            try self.b.store64(recv.val, new_len, 8);
            return removed;
        }
        if (args.len == 1 and std.mem.eql(u8, meth_name, "split_off")) {
            const at = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            const len = try self.b.load64(recv.val, 8);
            const tail = try self.sliceAccess(recv, parser.null_node, .{ .pair = .{ at, len } }, .checked);
            const result = try self.moveBuffer(deref_ty, tail);
            try self.b.store64(recv.val, at, 8);
            return result;
        }
        if (args.len == 1 and std.mem.eql(u8, meth_name, "truncate")) {
            const new_len = try self.toScalar((try lowerArgument(self, args[0], typeck.TY_USIZE) orelse return self.poisonVal()));
            const len = try self.b.load64(recv.val, 8);
            const clamped = try self.b.select(.u64, try self.b.cmp(.cmp_ult, new_len, len), new_len, len);
            try self.truncateVec(recv, elem, len, clamped);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        if (string and std.mem.eql(u8, meth_name, "as_str")) {
            var bytes = try self.coerceToByteSlice(recv);
            bytes.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
            return bytes;
        }
        if (string and args.len == 0 and std.mem.eql(u8, meth_name, "into_bytes")) {
            return .{ .kind = .agg_ptr, .ty = try self.tctx.internVec(self.gpa, typeck.TY_U8), .val = recv.val };
        }
        if (string and args.len == 0 and std.mem.eql(u8, meth_name, "as_mut_vec")) {
            const vec_u8 = try self.tctx.internVec(self.gpa, typeck.TY_U8);
            return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, vec_u8, true), .val = recv.val };
        }
        if (std.mem.eql(u8, meth_name, "clear")) {
            try self.truncateVec(recv, elem, try self.b.load64(recv.val, 8), try self.b.constU64(0));
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
    }

    // 4. Built-in array `.len()` / `.is_empty()`.
    if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .array) {
        const arr_len = self.tctx.types.items(.b)[deref_ty];
        if (std.mem.eql(u8, meth_name, "len")) {
            return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(arr_len) };
        }
        if (std.mem.eql(u8, meth_name, "is_empty")) {
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(if (arr_len == 0) 1 else 0) };
        }
    }

    // Option and Result share a tag followed by a single payload slot.
    if (args.len == 0 and deref_ty < self.tctx.types.len) {
        const project_mut = std.mem.eql(u8, meth_name, "as_deref_mut");
        const project = project_mut or std.mem.eql(u8, meth_name, "as_deref");
        const is_mut = project_mut or std.mem.eql(u8, meth_name, "as_mut");
        const variant = self.tctx.types.items(.tag)[deref_ty];
        if ((project or is_mut or std.mem.eql(u8, meth_name, "as_ref")) and (variant == .option_ty or variant == .result_ty)) {
            const option = variant == .option_ty;
            const src_ptr = (try self.loadThroughRefs(recv)).val;
            const tag = try self.b.load64(src_ptr, 0);
            const payload = try self.b.gep(src_ptr, try self.b.constU64(8), 1);
            const inner = self.tctx.types.items(.a)[deref_ty];
            const other = if (project) try self.b.createBlock() else null;
            const view = if (other) |inactive| blk: {
                // Only Some (1) and Ok (0) have a live T.
                const active = try self.b.createBlock();
                try self.b.branch(try self.b.cmp(.cmp_eq, tag, try self.b.constU64(@intFromBool(option))), active, inactive);
                self.b.switchToBlock(active);
                try self.b.sealBlock(active);
                break :blk try self.derefPayload(payload, inner, is_mut);
            } else Val{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner, is_mut), .val = payload };
            const out_ty = if (option)
                try self.tctx.internOption(self.gpa, view.ty)
            else
                try self.tctx.internResult(self.gpa, view.ty, try self.tctx.internRef(self.gpa, self.tctx.types.items(.b)[deref_ty], is_mut));
            const layout = self.tctx.layoutOf(out_ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.emitStoreTyped(slot, 8, view.ty, view);
            if (other) |inactive| {
                const done = try self.b.createBlock();
                try self.b.jump(done);
                self.b.switchToBlock(inactive);
                try self.b.sealBlock(inactive);
                if (!option) try self.b.store64(slot, payload, 8);
                try self.b.jump(done);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
            }
            try self.b.store64(slot, tag, 0);
            return .{ .kind = .agg_ptr, .ty = out_ty, .val = slot };
        }
    }

    if (deref_ty < self.tctx.types.len) {
        const tag = self.tctx.types.items(.tag)[deref_ty];
        if (tag == .option_ty or tag == .result_ty) {
            const inspect_err = tag == .result_ty and std.mem.eql(u8, meth_name, "inspect_err");
            if (args.len == 1 and (inspect_err or std.mem.eql(u8, meth_name, "inspect"))) {
                const value = try self.emitSnapshot((try self.loadThroughRefs(recv)).val, deref_ty);
                const payload = if (inspect_err) self.tctx.types.items(.b)[deref_ty] else self.tctx.types.items(.a)[deref_ty];
                const active = try self.b.cmp(if (inspect_err or tag == .option_ty) .cmp_ne else .cmp_eq, try self.b.load64(value.val, 0), try self.b.constU64(0));
                const visit = try self.b.createBlock();
                const done = try self.b.createBlock();
                try self.b.branch(active, visit, done);
                self.b.switchToBlock(visit);
                try self.b.sealBlock(visit);
                _ = try invokeCombinatorCallable(self, args[0], .{
                    .kind = .scalar,
                    .ty = try self.tctx.internRef(self.gpa, payload, false),
                    .val = try self.b.gep(value.val, try self.b.constU64(8), 1),
                }, typeck.TY_VOID);
                if (!self.isTerminated()) try self.b.jump(done);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
                return value;
            }
            if (args.len == 1 and std.mem.eql(u8, meth_name, "unwrap_or"))
                return self.lowerUnwrapOr((try self.loadThroughRefs(recv)).val, deref_ty, .{ .eager = args[0] });
            if (args.len == 1 and std.mem.eql(u8, meth_name, "unwrap_or_else"))
                return self.lowerUnwrapOr((try self.loadThroughRefs(recv)).val, deref_ty, .{ .lazy = args[0] });
            if (args.len == 0 and std.mem.eql(u8, meth_name, "unwrap_or_default"))
                return self.lowerUnwrapOr((try self.loadThroughRefs(recv)).val, deref_ty, .default);
        }
    }

    if (args.len == 0 and std.mem.eql(u8, meth_name, "transpose") and deref_ty < self.tctx.types.len) {
        const outer = self.tctx.types.items(.tag)[deref_ty];
        if (outer == .option_ty or outer == .result_ty) {
            const inner = self.tctx.types.items(.a)[deref_ty];
            const tag = self.tctx.types.items(.tag)[inner];
            if ((outer == .option_ty and tag == .result_ty) or (outer == .result_ty and tag == .option_ty))
                return transpose(self, (try self.loadThroughRefs(recv)).val, deref_ty, outer == .option_ty);
        }
    }

    // 5. Built-in `Option<T>` methods & combinators: `.is_some()`, `.is_none()`, `.unwrap()`, `.expect()`, `.unwrap_or()`, `.map()`, `.map_or()`, `.and_then()`.
    if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .option_ty) {
        const inner_ty = self.tctx.types.items(.a)[deref_ty];
        const opt_ptr = (try self.loadThroughRefs(recv)).val;
        if (args.len == 0 and std.mem.eql(u8, meth_name, "flatten") and self.tctx.types.items(.tag)[inner_ty] == .option_ty)
            return self.lowerUnwrapOr(opt_ptr, deref_ty, .default);
        if (args.len == 1) {
            if (std.meta.stringToEnum(OptionBinary, meth_name)) |op|
                return self.lowerOptionBinary(op, opt_ptr, deref_ty, args[0], hint_ty);
        }
        if (std.mem.eql(u8, meth_name, "is_some")) {
            const tag_v = try self.b.load64(opt_ptr, 0);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)) };
        }
        if (std.mem.eql(u8, meth_name, "is_none")) {
            const tag_v = try self.b.load64(opt_ptr, 0);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0)) };
        }
        if (unwrap_unchecked) {
            if (inner_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            return self.emitLoadTyped(opt_ptr, 8, inner_ty);
        }
        if (std.mem.eql(u8, meth_name, "unwrap") or std.mem.eql(u8, meth_name, "expect")) {
            // Evaluate `expect(msg)` argument eagerly so side effects are preserved.
            for (args) |arg_n| _ = (try lowerArgument(self, arg_n, typeck.TY_ERROR) orelse return self.poisonVal());
            if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
            const tag_v = try self.b.load64(opt_ptr, 0);
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)));
            return self.emitLoadTyped(opt_ptr, 8, inner_ty);
        }
        if ((std.mem.eql(u8, meth_name, "copied") or std.mem.eql(u8, meth_name, "cloned")) and args.len == 0) {
            const inner_tag = self.tctx.types.items(.tag)[inner_ty];
            const fat = inner_ty == typeck.TY_STR or self.tctx.isFatSlice(inner_ty) or self.tctx.isFatDyn(inner_ty);
            if (!fat and inner_tag != .ref_imm and inner_tag != .ref_mut) return error.UnsupportedConstruct;
            const val_ty = if (fat) inner_ty else self.tctx.types.items(.a)[inner_ty];
            const out_ty = if (fat) deref_ty else try self.tctx.internOption(self.gpa, val_ty);
            const layout = self.tctx.layoutOf(out_ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            const tag_v = try self.b.load64(opt_ptr, 0);
            try self.b.store64(slot, tag_v, 0);
            const some_blk = try self.b.createBlock();
            const done_blk = try self.b.createBlock();
            try self.b.branch(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)), some_blk, done_blk);
            self.b.switchToBlock(some_blk);
            try self.b.sealBlock(some_blk);
            const loaded = if (fat)
                try self.emitLoadTyped(opt_ptr, 8, inner_ty)
            else
                try self.emitLoadTyped(try self.b.load64(opt_ptr, 8), 0, val_ty);
            const payload = if (!fat and std.mem.eql(u8, meth_name, "cloned")) try self.emitDeepClone(loaded, val_ty) else loaded;
            try self.emitStoreTyped(slot, 8, val_ty, payload);
            try self.b.jump(done_blk);
            self.b.switchToBlock(done_blk);
            try self.b.sealBlock(done_blk);
            return .{ .kind = .agg_ptr, .ty = out_ty, .val = slot };
        }
        if (std.mem.eql(u8, meth_name, "map") and args.len == 1) {
            return self.lowerConditionalOption(try self.b.load64(opt_ptr, 0), .{
                .map = .{ .ptr = opt_ptr, .ty = inner_ty, .func = args[0] },
            }, hint_ty);
        }
        if (std.mem.eql(u8, meth_name, "map_or") and args.len == 2) {
            // Evaluate the default eagerly, before branching on the tag.
            const on_none = (try lowerArgument(self, args[0], hint_ty) orelse return self.poisonVal());
            return self.lowerPayloadMapOr(.some, opt_ptr, inner_ty, on_none, args[1], hint_ty);
        }
        const is_none_or = std.mem.eql(u8, meth_name, "is_none_or");
        if (args.len == 1 and (is_none_or or std.mem.eql(u8, meth_name, "is_some_and"))) {
            const on_none = Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(@intFromBool(is_none_or)) };
            return self.lowerPayloadMapOr(.some, opt_ptr, inner_ty, on_none, args[0], typeck.TY_BOOL);
        }
        if (std.mem.eql(u8, meth_name, "and_then") and args.len == 1) {
            return self.lowerOptionAndThen(opt_ptr, inner_ty, args[0], hint_ty);
        }
        if (std.mem.eql(u8, meth_name, "or_else") and args.len == 1) {
            return self.lowerUnwrapOr(opt_ptr, deref_ty, .{ .or_else = args[0] });
        }
        const insert = args.len == 1 and std.mem.eql(u8, meth_name, "insert");
        const replace = args.len == 1 and std.mem.eql(u8, meth_name, "replace");
        const get_value = args.len == 1 and std.mem.eql(u8, meth_name, "get_or_insert");
        const get_with = args.len == 1 and std.mem.eql(u8, meth_name, "get_or_insert_with");
        const get_default = args.len == 0 and std.mem.eql(u8, meth_name, "get_or_insert_default");
        if (insert or replace or get_value or get_with or get_default) {
            const eager = if (insert or replace or get_value) (try lowerArgument(self, args[0], inner_ty) orelse return self.poisonVal()) else null;
            if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };

            var old: ValueId = NONE;
            const done = if (insert or replace) null else try self.b.createBlock();
            if (done) |join| {
                const present = try self.b.createBlock();
                const vacant = try self.b.createBlock();
                try self.b.branch(try self.b.load64(opt_ptr, 0), present, vacant);
                self.b.switchToBlock(present);
                try self.b.sealBlock(present);
                if (eager) |unused| try self.dropValue(unused);
                try self.b.jump(join);
                self.b.switchToBlock(vacant);
                try self.b.sealBlock(vacant);
            } else if (replace) {
                old = (try self.emitSnapshot(opt_ptr, deref_ty)).val;
            } else {
                try self.dropValue(.{ .kind = .agg_ptr, .ty = deref_ty, .val = opt_ptr });
            }

            const new_value = eager orelse if (get_with)
                try self.invokeInlineCallableZero(args[0], inner_ty)
            else
                try self.emitDefaultValue(inner_ty);
            if (!self.isTerminated()) {
                if (inner_ty != typeck.TY_VOID) try self.emitStoreTyped(opt_ptr, 8, inner_ty, new_value);
                try self.b.store64(opt_ptr, try self.b.constU64(1), 0);
                if (done) |join| try self.b.jump(join);
            }
            if (done) |join| {
                self.b.switchToBlock(join);
                try self.b.sealBlock(join);
            }
            if (replace) return .{ .kind = .agg_ptr, .ty = deref_ty, .val = old };
            const payload = try self.b.gep(opt_ptr, try self.b.constU64(8), 1);
            return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner_ty, true), .val = payload };
        }
        if (std.mem.eql(u8, meth_name, "take") and args.len == 0) {
            const layout = self.tctx.layoutOf(deref_ty);
            const copy_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            try self.emitCopyBytes(copy_slot, opt_ptr, layout.size);
            try self.b.store64(opt_ptr, try self.b.constU64(0), 0);
            return .{ .kind = .agg_ptr, .ty = deref_ty, .val = copy_slot };
        }
        if ((std.mem.eql(u8, meth_name, "ok_or") or std.mem.eql(u8, meth_name, "ok_or_else")) and args.len == 1) {
            const is_else = std.mem.eql(u8, meth_name, "ok_or_else");
            const err_hint: TypeId = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
                self.tctx.types.items(.b)[hint_ty]
            else
                typeck.TY_ERROR;
            const eager_err: ?Val = if (!is_else) (try lowerArgument(self, args[0], err_hint) orelse return self.poisonVal()) else null;
            const tag_v = try self.b.load64(opt_ptr, 0);
            const some_blk = try self.b.createBlock();
            const none_blk = try self.b.createBlock();
            const merge_blk = try self.b.createBlock();
            try self.b.branch(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)), some_blk, none_blk);

            self.b.switchToBlock(none_blk);
            try self.b.sealBlock(none_blk);
            const ev = if (eager_err) |e| e else try self.invokeInlineCallableZero(args[0], err_hint);
            // A directly enclosing ? can require error conversion even
            // when the success expression has no expected type.
            const ast = self.ast();
            const parent = call_node + 1;
            const ret = self.abi.ret_ty;
            const propagate = parent < ast.nodes.len and ast.nodes.items(.tag)[parent] == .expr_try and
                ast.nodes.items(.lhs)[parent] == call_node and ret < self.tctx.types.len and
                self.tctx.types.items(.tag)[ret] == .result_ty;
            const target = if (propagate) self.tctx.types.items(.b)[ret] else err_hint;
            const err_ty = if (self.isBoxedError(target)) target else if (err_hint != typeck.TY_ERROR) err_hint else ev.ty;
            const payload_err = if (err_ty != ev.ty and self.isBoxedError(err_ty)) try self.boxErrorMessage(err_ty, ev) else ev;
            const res_ty = try self.tctx.internResult(self.gpa, inner_ty, err_ty);
            const res_l = self.tctx.layoutOf(res_ty);
            const out_slot = try self.emitEntryAlloca(@max(res_l.size, 8), @max(res_l.@"align", 8));
            try self.b.store64(out_slot, try self.b.constU64(1), 0);
            if (err_ty != typeck.TY_VOID) try self.emitStoreTyped(out_slot, 8, err_ty, payload_err);
            try self.b.jump(merge_blk);

            self.b.switchToBlock(some_blk);
            try self.b.sealBlock(some_blk);
            try self.b.store64(out_slot, try self.b.constU64(0), 0);
            if (inner_ty != typeck.TY_VOID) {
                const iv = try self.emitLoadTyped(opt_ptr, 8, inner_ty);
                try self.emitStoreTyped(out_slot, 8, inner_ty, iv);
            }
            try self.b.jump(merge_blk);

            self.b.switchToBlock(merge_blk);
            try self.b.sealBlock(merge_blk);
            return .{ .kind = .agg_ptr, .ty = res_ty, .val = out_slot };
        }
        if (std.mem.eql(u8, meth_name, "filter") and args.len == 1) {
            const layout = self.tctx.layoutOf(deref_ty);
            const out_slot = try self.emitEntryAlloca(@max(layout.size, 8), @max(layout.@"align", 8));
            try self.b.store64(out_slot, try self.b.constU64(0), 0);
            const tag_v = try self.b.load64(opt_ptr, 0);
            const check_blk = try self.b.createBlock();
            const keep_blk = try self.b.createBlock();
            const done_blk = try self.b.createBlock();
            try self.b.branch(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)), check_blk, done_blk);

            self.b.switchToBlock(check_blk);
            try self.b.sealBlock(check_blk);
            const ref_ptr = try self.b.gep(opt_ptr, try self.b.constU64(8), 1);
            const ref_ty = try self.tctx.internRef(self.gpa, inner_ty, false);
            const pred_v = try invokeCombinatorCallable(self, args[0], .{ .kind = .scalar, .ty = ref_ty, .val = ref_ptr }, typeck.TY_BOOL);
            try self.b.branch(try self.toScalar(pred_v), keep_blk, done_blk);

            self.b.switchToBlock(keep_blk);
            try self.b.sealBlock(keep_blk);
            try self.emitCopyBytes(out_slot, opt_ptr, layout.size);
            try self.b.jump(done_blk);

            self.b.switchToBlock(done_blk);
            try self.b.sealBlock(done_blk);
            return .{ .kind = .agg_ptr, .ty = deref_ty, .val = out_slot };
        }
    }

    // 6. Built-in `Result<T, E>` methods & combinators: `.is_ok()`, `.is_err()`, `.unwrap()`, `.expect()`, `.ok()`, `.map()`.
    if (deref_ty < self.tctx.types.len and self.tctx.types.items(.tag)[deref_ty] == .result_ty) {
        const ok_ty = self.tctx.types.items(.a)[deref_ty];
        const err_ty = self.tctx.types.items(.b)[deref_ty];
        const res_ptr = try self.toScalar(recv);
        const lazy_context = std.mem.eql(u8, meth_name, "with_context");
        if (args.len == 1 and (lazy_context or std.mem.eql(u8, meth_name, "context"))) {
            const eager = if (lazy_context) null else (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal());
            const erased = try self.tctx.internAnyhowError(self.gpa, self.ws);
            const result_ty = try self.tctx.internResult(self.gpa, ok_ty, erased);
            const layout = self.tctx.layoutOf(result_ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            const failed = try self.b.load64(res_ptr, 0);
            try self.b.store64(slot, failed, 0);
            const failure = try self.b.createBlock();
            const success = try self.b.createBlock();
            const done = try self.b.createBlock();
            try self.b.branch(failed, failure, success);
            self.b.switchToBlock(success);
            try self.b.sealBlock(success);
            if (ok_ty != typeck.TY_VOID) try self.emitStoreTyped(slot, 8, ok_ty, try self.emitLoadTyped(res_ptr, 8, ok_ty));
            try self.b.jump(done);
            self.b.switchToBlock(failure);
            try self.b.sealBlock(failure);
            const context = eager orelse try self.invokeInlineCallableZero(args[0], typeck.TY_ERROR);
            if (!self.isTerminated()) {
                const cause = try self.eraseError(try self.emitLoadTyped(res_ptr, 8, err_ty), erased);
                try self.emitStoreTyped(slot, 8, erased, try self.errorWithCause(context, erased, .{ .cause = cause }));
                try self.b.jump(done);
            }
            self.b.switchToBlock(done);
            try self.b.sealBlock(done);
            return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
        }
        if (std.mem.eql(u8, meth_name, "is_ok")) {
            const tag_v = try self.b.load64(res_ptr, 0);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0)) };
        }
        if (std.mem.eql(u8, meth_name, "is_err")) {
            const tag_v = try self.b.load64(res_ptr, 0);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)) };
        }
        if (unwrap_unchecked or (args.len == 0 and std.mem.eql(u8, meth_name, "unwrap_err_unchecked"))) {
            const payload_ty = if (unwrap_unchecked) ok_ty else err_ty;
            if (payload_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            return self.emitLoadTyped(res_ptr, 8, payload_ty);
        }
        if (std.mem.eql(u8, meth_name, "unwrap") or std.mem.eql(u8, meth_name, "expect")) {
            for (args) |arg_n| _ = (try lowerArgument(self, arg_n, typeck.TY_ERROR) orelse return self.poisonVal());
            if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
            const tag_v = try self.b.load64(res_ptr, 0);
            try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0)));
            if (ok_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            return self.emitLoadTyped(res_ptr, 8, ok_ty);
        }
        if (args.len == 0 and (std.mem.eql(u8, meth_name, "ok") or std.mem.eql(u8, meth_name, "err"))) {
            const want_err = std.mem.eql(u8, meth_name, "err");
            const payload_ty = if (want_err) err_ty else ok_ty;
            const tag_v = try self.b.load64(res_ptr, 0);
            const present = try self.b.cmp(if (want_err) .cmp_ne else .cmp_eq, tag_v, try self.b.constU64(0));
            const opt_ty = try self.tctx.internOption(self.gpa, payload_ty);
            const layout = self.tctx.layoutOf(opt_ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.b.store64(slot, present, 0);
            if (payload_ty != typeck.TY_VOID) {
                const ok_v = try self.emitLoadTyped(res_ptr, 8, payload_ty);
                try self.emitStoreTyped(slot, 8, payload_ty, ok_v);
            }
            return .{ .kind = .agg_ptr, .ty = opt_ty, .val = slot };
        }
        if (std.mem.eql(u8, meth_name, "unwrap_err") or std.mem.eql(u8, meth_name, "expect_err")) {
            for (args) |arg_n| _ = (try lowerArgument(self, arg_n, typeck.TY_ERROR) orelse return self.poisonVal());
            if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
            const tag_v = try self.b.load64(res_ptr, 0);
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ne, tag_v, try self.b.constU64(0)));
            if (err_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            return self.emitLoadTyped(res_ptr, 8, err_ty);
        }
        if (args.len == 1) {
            const op = std.meta.stringToEnum(ResultOp, meth_name);
            if (op) |method| return self.lowerResultMap((try self.loadThroughRefs(recv)).val, deref_ty, args[0], hint_ty, method);
        }
        if (std.mem.eql(u8, meth_name, "map_or") and args.len == 2) {
            const on_err = (try lowerArgument(self, args[0], hint_ty) orelse return self.poisonVal());
            return self.lowerPayloadMapOr(.ok, res_ptr, ok_ty, on_err, args[1], hint_ty);
        }
        const test_err = std.mem.eql(u8, meth_name, "is_err_and");
        if (args.len == 1 and (test_err or std.mem.eql(u8, meth_name, "is_ok_and"))) {
            const unmatched = Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.constU64(0) };
            return self.lowerPayloadMapOr(if (test_err) .err else .ok, res_ptr, if (test_err) err_ty else ok_ty, unmatched, args[0], typeck.TY_BOOL);
        }
        if (std.mem.eql(u8, meth_name, "map_err") and args.len == 1) {
            const err_hint: TypeId = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
                self.tctx.types.items(.b)[hint_ty]
            else
                typeck.TY_ERROR;
            const tag_v = try self.b.load64(res_ptr, 0);
            const ok_blk = try self.b.createBlock();
            const err_blk = try self.b.createBlock();
            const merge_blk = try self.b.createBlock();
            try self.b.branch(try self.b.cmp(.cmp_eq, tag_v, try self.b.constU64(0)), ok_blk, err_blk);

            self.b.switchToBlock(err_blk);
            try self.b.sealBlock(err_blk);
            const old_err = if (err_ty == typeck.TY_VOID)
                Val{ .kind = .void_val, .ty = typeck.TY_VOID }
            else
                try self.emitLoadTyped(res_ptr, 8, err_ty);
            const mapped_err = try invokeCombinatorCallable(self, args[0], old_err, err_hint);
            const new_err_ty = if (err_hint != typeck.TY_ERROR) err_hint else mapped_err.ty;
            const out_res_ty = try self.tctx.internResult(self.gpa, ok_ty, new_err_ty);
            const out_l = self.tctx.layoutOf(out_res_ty);
            const out_slot = try self.emitEntryAlloca(@max(out_l.size, 8), @max(out_l.@"align", 8));
            try self.b.store64(out_slot, try self.b.constU64(1), 0);
            if (new_err_ty != typeck.TY_VOID) try self.emitStoreTyped(out_slot, 8, new_err_ty, mapped_err);
            try self.b.jump(merge_blk);

            self.b.switchToBlock(ok_blk);
            try self.b.sealBlock(ok_blk);
            try self.b.store64(out_slot, try self.b.constU64(0), 0);
            if (ok_ty != typeck.TY_VOID) {
                const ov = try self.emitLoadTyped(res_ptr, 8, ok_ty);
                try self.emitStoreTyped(out_slot, 8, ok_ty, ov);
            }
            try self.b.jump(merge_blk);

            self.b.switchToBlock(merge_blk);
            try self.b.sealBlock(merge_blk);
            return .{ .kind = .agg_ptr, .ty = out_res_ty, .val = out_slot };
        }
    }

    // Builtins have no nominal item. Match the resolver's Rust path head
    // before trying borrowed buffer methods (notably Vec<u8> -> [u8]).
    const builtin_owner = self.tctx.builtinOwner(deref_ty);
    var receiver_owner: SymId = .empty;
    if (builtin_owner) |owner_name| {
        const owner = try self.ws.interner.intern(self.gpa, owner_name);
        receiver_owner = owner;
        const method = try self.ws.interner.intern(self.gpa, meth_name);
        if (self.res.lookupMethodOrTraitDefault(owner, method)) |item|
            return self.emitGenericItemCall(item, deref_ty, recv, args, self.ast().method_turbofish.get(call_node), hint_ty);
    }

    // The ABI borrows the buffer as the method's fat self pointer.
    if (string or self.tctx.sliceElemType(recv.ty) == typeck.TY_U8 or
        (self.tctx.types.items(.tag)[deref_ty] == .vec_ty and self.bufferElem(deref_ty) == typeck.TY_U8))
    {
        const owner = try self.ws.interner.intern(self.gpa, if (string) "str" else "[u8]");
        if (receiver_owner == .empty) receiver_owner = owner;
        const method = try self.ws.interner.intern(self.gpa, meth_name);
        if (self.res.lookupMethodOrTraitDefault(owner, method)) |item| {
            const target = if (string) typeck.TY_STR else try self.tctx.internSlice(self.gpa, typeck.TY_U8);
            return self.emitGenericItemCall(item, target, recv, args, self.ast().method_turbofish.get(call_node), hint_ty);
        }
    }

    if (!string and self.tctx.sliceElemType(recv.ty) != null) {
        if (self.ws.interner.lookup("slice")) |owner| {
            const method = try self.ws.interner.intern(self.gpa, meth_name);
            if (self.res.lookupMethodOrTraitDefault(owner, method)) |item|
                return self.emitGenericItemCall(item, deref_ty, recv, args, self.ast().method_turbofish.get(call_node), hint_ty);
        }
    }

    if (self.ws.interner.lookup(meth_name)) |sym| {
        if (try @import("traits.zig").arrayMethod(self, deref_ty, null, sym)) |item|
            return self.emitGenericItemCall(item, deref_ty, recv, args, self.ast().method_turbofish.get(call_node), hint_ty);
    }
    // 7. User-defined inherent method, trait impl method, inherited trait default method,
    //    OR blanket `impl<'a, M: Trait> Trait for &'a M` dispatch.
    if (self.tctx.structNameSym(deref_ty)) |owner_sym| {
        const meth_sym = try self.ws.interner.intern(self.gpa, meth_name);
        if (try self.lookupDotMethod(deref_ty, owner_sym, meth_sym)) |meth_item| {
            return self.emitGenericItemCall(meth_item, deref_ty, recv, args, self.ast().method_turbofish.get(call_node), hint_ty);
        }
        if (try self.derefMethod(deref_ty, false)) |shared| {
            if (depth == 8) return error.UnsupportedConstruct;
            var method = shared;
            // The first projection determines the borrow for the whole chain.
            const mutable = if (depth == 0)
                try self.needsMutableTarget(deref_ty, meth_sym)
            else
                self.tctx.types.items(.tag)[initial.ty] == .ref_mut;
            if (mutable) {
                // Lvalue lowering already strips one reference from locals.
                var source = initial.ty;
                if (depth == 0) {
                    const sym = try self.localPathSym(recv_node);
                    if (sym != .empty) {
                        if (self.lookupLocal(sym)) |local| source = local.ty;
                    }
                }
                try self.requireMutablePath(source, deref_ty);
                method = try self.derefMethod(deref_ty, true) orelse return error.UnsupportedConstruct;
            }
            const projected = try self.projectDeref(method, deref_ty, recv, mutable);
            const inner = self.tctx.derefType(projected.ty);
            const place: ?LvalueAddr = if (projected.kind == .scalar and inner != projected.ty)
                .{ .ptr = projected.val, .ty = inner }
            else
                null;
            return self.dispatchMethod(call_node, recv_node, meth_name, hint_ty, projected, place, depth + 1);
        }
        if (args.len == 1 and std.mem.eql(u8, meth_name, "write_all"))
            return self.emitWriterAll(recv, try self.coerceToByteSlice((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())), .bytes);
    } else {
        const method = try self.ws.interner.intern(self.gpa, meth_name);
        const local_iterator = self.iterators.contains(recv.val);
        if (self.lookupBlanketDefault(deref_ty, receiver_owner, method, local_iterator) orelse self.blanketMethod(deref_ty, method, null)) |item| {
            if (self.takesReceiver(item)) {
                // Generic Self can escape into a field. The local marker has no cursor storage.
                if (local_iterator) recv = try self.iteratorArgument(recv, typeck.TY_ERROR);
                return self.emitGenericItemCall(item, if (local_iterator) recv.ty else deref_ty, recv, args, self.ast().method_turbofish.get(call_node), hint_ty);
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

    if (args.len == 1 and std.mem.eql(u8, meth_name, "cmp"))
        return self.compareValues(recv, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()), false);
    if (args.len == 1 and meth_name.len == 2 and (meth_name[0] == 'l' or meth_name[0] == 'g') and (meth_name[1] == 't' or meth_name[1] == 'e')) {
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
                            const op: Op = if (meth_name[1] == 'e') .cmp_le else .cmp_lt;
                            const yes = if (meth_name[0] == 'l') try self.b.cmp(op, code, zero) else try self.b.cmp(op, zero, code);
                            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (partial) try self.b.bitAnd(yes, try self.b.load64(order.val, 0)) else yes };
                        }
                    }
                }
            }
        }
        const rhs = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
        const order = if (meth_name[0] == 'l') try self.compareKeys(recv, rhs) else try self.compareKeys(rhs, recv);
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (meth_name[1] == 'e') try self.b.bitOr(order.less, order.equal) else order.less };
    }
    if (args.len == 1 and std.mem.eql(u8, meth_name, "partial_cmp"))
        return self.compareValues(recv, (try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()), true);

    if (args.len == 1 and std.mem.eql(u8, meth_name, "hash")) {
        const hasher = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
        try @import("traits.zig").emitDerivedHash(self, recv, hasher, recv.ty);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }

    // Blanket ToString also covers built-in Display types such as ParseFloatError.
    if (args.len == 0 and std.mem.eql(u8, meth_name, "to_string")) {
        const dest = try self.newBuffer(try self.tctx.internString(self.gpa));
        try self.formatValue(dest, recv, "");
        return dest;
    }
    if (args.len == 1 and std.mem.eql(u8, meth_name, "fmt")) {
        const dest = try self.loadThroughRefs((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal()));
        if (dest.ty != try self.tctx.internString(self.gpa)) return error.UnsupportedConstruct;
        try self.formatValue(dest, recv, "");
        return self.formatOk();
    }

    if (args.len == 1 and (recv.kind == .agg_ptr or recv.kind == .slice or self.tctx.types.items(.tag)[deref_ty] == .enum_ty) and
        (std.mem.eql(u8, meth_name, "min") or std.mem.eql(u8, meth_name, "max")))
    {
        const rhs = (try lowerArgument(self, args[0], recv.ty) orelse return self.poisonVal());
        return self.selectExtremum(recv, rhs, std.mem.eql(u8, meth_name, "min"));
    }

    if (std.mem.eql(u8, meth_name, "into") and args.len == 0)
        return self.convertInto(recv, if (hint_ty == typeck.TY_ERROR) try self.traitBoundTarget(recv_node, recv.ty, .Into) else hint_ty);

    self.noteError("UnknownMethod", meth_name, call_node, "unknown method");
    if (self.opts.print_error) {
        std.debug.print("  -> unknown method: .{s} on type tag={s} (ty={d}) in {s}\n", .{ meth_name, if (deref_ty < self.tctx.types.len) @tagName(self.tctx.types.items(.tag)[deref_ty]) else "invalid", deref_ty, self.ws.interner.get(self.ws.files.items(.path)[self.file_id]) });
    }
    return error.UnknownFunction;
}

pub fn lowerUnwrapOr(self: *FnLowerer, ptr: ValueId, ty: TypeId, fallback: union(enum) { default, eager: NodeIndex, lazy: NodeIndex, or_else: NodeIndex }) anyerror!Val {
    // Option::or_else forwards the whole Some and expects an Option from the closure.
    const keep_option = fallback == .or_else;
    const inner_ty = if (keep_option) ty else self.tctx.types.items(.a)[ty];
    // Explicit defaults are eager. Default::default() runs only on None or Err.
    const eager: ?Val = if (fallback == .eager) try self.lowerExprWithHint(fallback.eager, inner_ty) else null;
    if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    if (inner_ty == typeck.TY_VOID and fallback != .lazy) return .{ .kind = .void_val, .ty = inner_ty };
    const tag_v = try self.b.load64(ptr, 0);
    const success = try self.b.cmp(if (self.tctx.types.items(.tag)[ty] == .option_ty) .cmp_ne else .cmp_eq, tag_v, try self.b.constU64(0));
    const success_blk = try self.b.createBlock();
    const default_blk = try self.b.createBlock();
    const merge_blk = try self.b.createBlock();
    const res_var = self.allocVarId();
    const res_len_var = self.allocVarId();
    var agg_slot: ValueId = NONE;
    if (self.tctx.isAggregate(inner_ty)) {
        const layout = self.tctx.layoutOf(inner_ty);
        agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    }
    try self.b.branch(success, success_blk, default_blk);

    self.b.switchToBlock(success_blk);
    try self.b.sealBlock(success_blk);
    if (inner_ty != typeck.TY_VOID) {
        const payload = try self.emitLoadTyped(ptr, if (keep_option) 0 else 8, inner_ty);
        if (agg_slot != NONE) {
            try self.emitStoreTyped(agg_slot, 0, inner_ty, payload);
        } else if (isPairKind(payload.kind)) {
            try self.b.writeVar(res_var, self.b.current_block, payload.val);
            try self.b.writeVar(res_len_var, self.b.current_block, payload.len);
        } else {
            try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(payload));
        }
    }
    try self.b.jump(merge_blk);

    self.b.switchToBlock(default_blk);
    try self.b.sealBlock(default_blk);
    const def_val = switch (fallback) {
        .default => try self.emitDefaultValue(inner_ty),
        .eager => eager.?,
        .or_else => |node| try self.invokeInlineCallableZero(node, ty),
        .lazy => |node| if (self.tctx.types.items(.tag)[ty] == .option_ty)
            try self.invokeInlineCallableZero(node, inner_ty)
        else blk: {
            const err_ty = self.tctx.types.items(.b)[ty];
            const err = if (err_ty == typeck.TY_VOID) Val{ .kind = .void_val, .ty = err_ty } else try self.emitLoadTyped(ptr, 8, err_ty);
            break :blk try invokeCombinatorCallable(self, node, err, inner_ty);
        },
    };
    if (inner_ty != typeck.TY_VOID and !self.isTerminated()) {
        if (agg_slot != NONE) {
            try self.emitStoreTyped(agg_slot, 0, inner_ty, def_val);
        } else if (isPairKind(def_val.kind)) {
            try self.b.writeVar(res_var, self.b.current_block, def_val.val);
            try self.b.writeVar(res_len_var, self.b.current_block, def_val.len);
        } else {
            try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(def_val));
        }
    }
    if (!self.isTerminated()) try self.b.jump(merge_blk);

    self.b.switchToBlock(merge_blk);
    try self.b.sealBlock(merge_blk);
    if (inner_ty == typeck.TY_VOID) return .{ .kind = .void_val, .ty = inner_ty };
    if (agg_slot != NONE) return .{ .kind = .agg_ptr, .ty = inner_ty, .val = agg_slot };
    if (isPairType(self.tctx, inner_ty)) {
        return .{ .kind = pairKind(self.tctx, inner_ty), .ty = inner_ty, .val = try self.b.readVar(res_var, merge_blk), .len = try self.b.readVar(res_len_var, merge_blk) };
    }
    return .{ .kind = .scalar, .ty = inner_ty, .val = try self.b.readVar(res_var, merge_blk) };
}

pub const OptionBinary = enum { @"or", @"and", xor, zip };

pub fn dropOptionPayloadIf(self: *FnLowerer, opt: Val, discard: ValueId) anyerror!void {
    const inner = self.tctx.types.items(.a)[opt.ty];
    if (!self.mayNeedDrop(inner)) return;
    const drop = try self.b.createBlock();
    const done = try self.b.createBlock();
    try self.b.branch(discard, drop, done);
    self.b.switchToBlock(drop);
    try self.b.sealBlock(drop);
    try self.visitField(null, opt.val, 8, inner);
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
}

pub fn lowerOptionBinary(self: *FnLowerer, op: OptionBinary, ptr: ValueId, ty: TypeId, node: NodeIndex, hint: TypeId) anyerror!Val {
    const rhs_hint = switch (op) {
        .@"or", .xor => ty,
        .@"and" => hint,
        .zip => blk: {
            if (hint < self.tctx.types.len and self.tctx.types.items(.tag)[hint] == .option_ty) {
                if (self.tupleField(self.tctx.types.items(.a)[hint], 1)) |field|
                    break :blk try self.tctx.internOption(self.gpa, field.ty);
            }
            break :blk typeck.TY_ERROR;
        },
    };
    // An eager argument can mutate the receiver's original place.
    const left = try self.emitSnapshot(ptr, ty);
    const rhs = try self.lowerExprWithHint(node, rhs_hint);
    if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    if (rhs.ty >= self.tctx.types.len or self.tctx.types.items(.tag)[rhs.ty] != .option_ty) return error.UnsupportedConstruct;
    const present = try self.b.load64(left.val, 0);
    const other = try self.b.load64(rhs.val, 0);
    const both = try self.b.bitAnd(present, other);
    if (op == .@"or" or op == .xor) {
        if (rhs.ty != ty) return error.UnsupportedConstruct;
        const result = try self.emitSnapshot(try self.b.select(.ptr, present, left.val, rhs.val), ty);
        if (op == .xor) {
            try self.b.store64(result.val, try self.b.cmp(.cmp_ne, present, other), 0);
            try self.dropOptionPayloadIf(left, both);
        }
        try self.dropOptionPayloadIf(rhs, both);
        return result;
    }
    try self.dropOptionPayloadIf(left, if (op == .zip) try self.b.bitXor(present, both) else present);
    try self.dropOptionPayloadIf(rhs, try self.b.bitXor(other, both));
    if (op == .zip) return self.lowerConditionalOption(both, .{ .zip = .{ .left = left, .right = rhs } }, hint);
    const result = try self.emitSnapshot(rhs.val, rhs.ty);
    try self.b.store64(result.val, both, 0);
    return result;
}

pub const ConditionalPayload = union(enum) {
    zip: struct { left: Val, right: Val },
    eager: NodeIndex,
    lazy: NodeIndex,
    map: struct { ptr: ValueId, ty: TypeId, func: NodeIndex },
};

pub fn lowerConditionalOption(self: *FnLowerer, tag_v: ValueId, source: ConditionalPayload, hint_ty: TypeId) anyerror!Val {
    const out_inner_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .option_ty)
        self.tctx.types.items(.a)[hint_ty]
    else
        typeck.TY_ERROR;
    // then_some evaluates its argument even when the receiver is false.
    const eager: ?Val = if (source == .eager) try self.lowerExprWithHint(source.eager, out_inner_hint) else null;
    if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    const some_blk = try self.b.createBlock();
    const none_blk = try self.b.createBlock();
    const merge_blk = try self.b.createBlock();
    try self.b.branch(tag_v, some_blk, none_blk);

    self.b.switchToBlock(some_blk);
    try self.b.sealBlock(some_blk);
    const mapped = switch (source) {
        .eager => eager.?,
        .lazy => |func| try self.invokeInlineCallableZero(func, out_inner_hint),
        .zip => |z| try self.tuplePair(
            try self.emitLoadTyped(z.left.val, 8, self.tctx.types.items(.a)[z.left.ty]),
            try self.emitLoadTyped(z.right.val, 8, self.tctx.types.items(.a)[z.right.ty]),
        ),
        .map => |m| try invokeCombinatorCallable(self, m.func, try self.emitLoadTyped(m.ptr, 8, m.ty), out_inner_hint),
    };
    const out_opt_ty = try self.tctx.internOption(self.gpa, mapped.ty);
    const layout = self.tctx.layoutOf(out_opt_ty);
    const out_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    if (!self.isTerminated()) {
        try self.b.store64(out_slot, try self.b.constU64(1), 0);
        if (mapped.ty != typeck.TY_VOID) try self.emitStoreTyped(out_slot, 8, mapped.ty, mapped);
        try self.b.jump(merge_blk);
    }

    self.b.switchToBlock(none_blk);
    try self.b.sealBlock(none_blk);
    try self.b.store64(out_slot, try self.b.constU64(0), 0);
    try self.b.jump(merge_blk);

    self.b.switchToBlock(merge_blk);
    try self.b.sealBlock(merge_blk);
    return .{ .kind = .agg_ptr, .ty = out_opt_ty, .val = out_slot };
}

fn invokeCombinatorCallable(self: *FnLowerer, node: NodeIndex, arg: Val, hint: TypeId) anyerror!Val {
    const a = self.ast();
    if (a.nodes.items(.tag)[node] != .expr_path) return self.invokeInlineCallable(node, arg, hint);
    const path = self.collectPathSegments(a.nodes.items(.lhs)[node], a.nodes.items(.rhs)[node]);
    if (path.len == 0) return self.invokeInlineCallable(node, arg, hint);
    const name = self.tokSlice(path.toks[path.len - 1]);
    const eq = std.mem.eql;
    if (path.len == 1 and self.lookupLocal(try self.ws.interner.intern(self.gpa, name)) != null)
        return self.invokeInlineCallable(node, arg, hint);

    if (eq(u8, name, "drop") and try self.isMemDrop(path)) {
        try self.dropValue(arg);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    if (try self.resolveFreeFnItem(path)) |item| {
        const sig = self.tctx.fn_sigs.get(item) orelse return error.UnknownFunction;
        const params = self.tctx.fnSigParams(sig);
        if (params.len != 1) return error.UnsupportedConstruct;
        const declared = try typeck.extractFnGenericParams(self.gpa, self.ws, self.res.items.items(.file_id)[item], self.res.items.items(.ast_node)[item]);
        const generics = try sig.withInputs(declared);
        var types: [4]TypeId = @splat(typeck.TY_ERROR);
        if (generics.len != 0) {
            const infer = @import("call.zig").inferCallType;
            infer(self.tctx, generics, &types, params[0].ty, arg.ty, true);
            if (types[0] == typeck.TY_ERROR and declared.len == 0 and generics.len == 1) types[0] = arg.ty;
            if (hint != typeck.TY_ERROR) infer(self.tctx, generics, &types, sig.ret_ty, hint, false);
        }
        const id = try @import("traits.zig").ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, typeck.TY_ERROR, types);
        return self.emitPreEvaluatedCall(id, null, &.{arg});
    }

    if (path.len >= 2 and try self.scopedOwner(path) == null) {
        const owner = if (self.importedOwner(path)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(path.toks[path.len - 2]);
        const ty = self.tctx.derefAll(arg.ty);
        const tag = self.tctx.types.items(.tag)[ty];
        if (eq(u8, owner, "str") and eq(u8, name, "to_owned") and ty == typeck.TY_STR)
            return self.copyBuffer(try self.tctx.internString(self.gpa), arg);
        if (eq(u8, owner, "String") and eq(u8, name, "as_str") and tag == .string_ty) {
            var view = try self.coerceToByteSlice(arg);
            view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
            return view;
        }
        if (eq(u8, owner, "Vec") and eq(u8, name, "as_slice") and tag == .vec_ty) {
            var view = try self.coerceToByteSlice(arg);
            view.ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, self.tctx.types.items(.a)[ty]), false);
            return view;
        }
        if (eq(u8, owner, "PathBuf") and eq(u8, name, "as_path") and ty == try self.pathBufType())
            return self.borrowedPath(arg);
        if (eq(u8, owner, "Option") and tag == .option_ty and (eq(u8, name, "is_some") or eq(u8, name, "is_none"))) {
            const ptr = (try self.loadThroughRefs(arg)).val;
            const present = try self.b.load64(ptr, 0);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (eq(u8, name, "is_some")) .cmp_ne else .cmp_eq, present, try self.b.constU64(0)) };
        }
        if (eq(u8, name, "as_ref") and (eq(u8, owner, "Arc") or eq(u8, owner, "Box") or eq(u8, owner, "Rc"))) {
            var box = arg;
            while (self.tctx.types.items(.tag)[box.ty] == .ref_imm or self.tctx.types.items(.tag)[box.ty] == .ref_mut)
                box = try self.emitLoadTyped(box.val, 0, self.tctx.derefType(box.ty));
            if (self.tctx.types.items(.tag)[box.ty] == .box_ty) {
                box.ty = try self.tctx.internRef(self.gpa, self.tctx.derefType(box.ty), false);
                return box;
            }
        }
    }
    return self.invokeInlineCallable(node, arg, hint);
}

pub fn lowerPayloadMapOr(self: *FnLowerer, variant: enum { some, ok, err }, opt_ptr: ValueId, inner_ty: TypeId, def_v: Val, fn_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    const tag_v = try self.b.load64(opt_ptr, 0);
    const some_blk = try self.b.createBlock();
    const none_blk = try self.b.createBlock();
    const merge_blk = try self.b.createBlock();
    const res_var = self.allocVarId();
    const res_len_var = self.allocVarId();
    var agg_slot: ValueId = NONE;
    const match_zero = variant == .ok;
    try self.b.branch(tag_v, if (match_zero) none_blk else some_blk, if (match_zero) some_blk else none_blk);

    self.b.switchToBlock(some_blk);
    try self.b.sealBlock(some_blk);
    const payload = if (inner_ty == typeck.TY_VOID) Val{ .kind = .void_val, .ty = inner_ty } else try self.emitLoadTyped(opt_ptr, 8, inner_ty);
    const mapped = try invokeCombinatorCallable(self, fn_node, payload, if (def_v.ty != typeck.TY_ERROR) def_v.ty else hint_ty);
    const res_ty = if (mapped.ty != typeck.TY_VOID and mapped.ty != typeck.TY_ERROR) mapped.ty else def_v.ty;
    const res_kind = if (mapped.kind != .void_val) mapped.kind else def_v.kind;
    if (res_kind == .agg_ptr) {
        const layout = self.tctx.layoutOf(res_ty);
        agg_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
        try self.emitStoreTyped(agg_slot, 0, res_ty, mapped);
    } else if (isPairKind(res_kind)) {
        try self.b.writeVar(res_var, self.b.current_block, mapped.val);
        try self.b.writeVar(res_len_var, self.b.current_block, mapped.len);
    } else if (res_kind == .scalar) {
        try self.b.writeVar(res_var, self.b.current_block, mapped.val);
    }
    if (!self.isTerminated()) try self.b.jump(merge_blk);

    self.b.switchToBlock(none_blk);
    try self.b.sealBlock(none_blk);
    if (agg_slot != NONE) {
        try self.emitStoreTyped(agg_slot, 0, res_ty, def_v);
    } else if (isPairKind(res_kind)) {
        try self.b.writeVar(res_var, self.b.current_block, def_v.val);
        try self.b.writeVar(res_len_var, self.b.current_block, def_v.len);
    } else if (res_kind == .scalar) {
        try self.b.writeVar(res_var, self.b.current_block, try self.toScalar(def_v));
    }
    try self.b.jump(merge_blk);

    self.b.switchToBlock(merge_blk);
    try self.b.sealBlock(merge_blk);
    if (agg_slot != NONE) return .{ .kind = .agg_ptr, .ty = res_ty, .val = agg_slot };
    if (isPairKind(res_kind)) {
        return .{ .kind = pairKind(self.tctx, res_ty), .ty = res_ty, .val = try self.b.readVar(res_var, merge_blk), .len = try self.b.readVar(res_len_var, merge_blk) };
    }
    if (res_kind == .scalar) return .{ .kind = .scalar, .ty = res_ty, .val = try self.b.readVar(res_var, merge_blk) };
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub fn lowerOptionAndThen(self: *FnLowerer, opt_ptr: ValueId, inner_ty: TypeId, fn_node: NodeIndex, hint_ty: TypeId) anyerror!Val {
    const tag_v = try self.b.load64(opt_ptr, 0);
    const some_blk = try self.b.createBlock();
    const none_blk = try self.b.createBlock();
    const merge_blk = try self.b.createBlock();
    try self.b.branch(tag_v, some_blk, none_blk);

    self.b.switchToBlock(some_blk);
    try self.b.sealBlock(some_blk);
    const payload = try self.emitLoadTyped(opt_ptr, 8, inner_ty);
    const mapped = try invokeCombinatorCallable(self, fn_node, payload, hint_ty);
    const out_opt_ty = mapped.ty;
    const layout = self.tctx.layoutOf(out_opt_ty);
    const out_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    if (!self.isTerminated()) {
        try self.emitStoreTyped(out_slot, 0, out_opt_ty, mapped);
        try self.b.jump(merge_blk);
    }

    self.b.switchToBlock(none_blk);
    try self.b.sealBlock(none_blk);
    try self.b.store64(out_slot, try self.b.constU64(0), 0);
    try self.b.jump(merge_blk);

    self.b.switchToBlock(merge_blk);
    try self.b.sealBlock(merge_blk);
    return .{ .kind = .agg_ptr, .ty = out_opt_ty, .val = out_slot };
}

pub const ResultOp = enum { map, and_then, or_else, @"and", @"or" };

pub fn lowerResultMap(self: *FnLowerer, ptr: ValueId, ty: TypeId, arg: NodeIndex, hint_ty: TypeId, op: ResultOp) anyerror!Val {
    const on_err = op == .@"or" or op == .or_else;
    const eager = op == .@"or" or op == .@"and";
    const flatten = op != .map;
    const input = if (on_err) self.tctx.types.items(.b)[ty] else self.tctx.types.items(.a)[ty];
    const kept = if (on_err) self.tctx.types.items(.a)[ty] else self.tctx.types.items(.b)[ty];
    const output_hint = if (hint_ty < self.tctx.types.len and self.tctx.types.items(.tag)[hint_ty] == .result_ty)
        if (on_err) self.tctx.types.items(.b)[hint_ty] else self.tctx.types.items(.a)[hint_ty]
    else
        typeck.TY_ERROR;
    const arg_hint = if (!flatten) output_hint else if (kept == typeck.TY_VOID or kept == typeck.TY_ERROR or (op == .and_then and output_hint == typeck.TY_ERROR))
        hint_ty
    else if (on_err)
        try self.tctx.internResult(self.gpa, kept, output_hint)
    else
        try self.tctx.internResult(self.gpa, output_hint, kept);

    // Eager operands may overwrite the receiver's backing place.
    const res_ptr = if (eager) (try self.emitSnapshot(ptr, ty)).val else ptr;
    const rhs = if (eager) try self.lowerExprWithHint(arg, arg_hint) else null;
    if (self.isTerminated()) return .{ .kind = .void_val, .ty = typeck.TY_NEVER };
    const tag_v = try self.b.load64(res_ptr, 0);
    const selected = try self.b.cmp(if (on_err) .cmp_ne else .cmp_eq, tag_v, try self.b.constU64(0));
    const apply_blk = try self.b.createBlock();
    const keep_blk = try self.b.createBlock();
    const merge_blk = try self.b.createBlock();
    try self.b.branch(selected, apply_blk, keep_blk);

    self.b.switchToBlock(apply_blk);
    try self.b.sealBlock(apply_blk);
    const mapped = rhs orelse blk: {
        const payload = if (input == typeck.TY_VOID) Val{ .kind = .void_val, .ty = typeck.TY_VOID } else try self.emitLoadTyped(res_ptr, 8, input);
        break :blk try invokeCombinatorCallable(self, arg, payload, arg_hint);
    };
    if (eager and self.mayNeedDrop(input)) try self.visitField(null, res_ptr, 8, input);
    if (flatten) {
        if (mapped.ty >= self.tctx.types.len or self.tctx.types.items(.tag)[mapped.ty] != .result_ty) return error.UnsupportedConstruct;
        const shared = if (on_err) self.tctx.types.items(.a)[mapped.ty] else self.tctx.types.items(.b)[mapped.ty];
        if (shared != kept and kept != typeck.TY_VOID and kept != typeck.TY_ERROR) return error.UnsupportedConstruct;
    }
    const out_res_ty = if (flatten) mapped.ty else try self.tctx.internResult(self.gpa, mapped.ty, kept);
    const layout = self.tctx.layoutOf(out_res_ty);
    const out_slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    if (!self.isTerminated()) {
        if (flatten) {
            try self.emitStoreTyped(out_slot, 0, mapped.ty, mapped);
        } else {
            try self.b.store64(out_slot, try self.b.constU64(0), 0);
            if (mapped.ty != typeck.TY_VOID) try self.emitStoreTyped(out_slot, 8, mapped.ty, mapped);
        }
        try self.b.jump(merge_blk);
    }

    self.b.switchToBlock(keep_blk);
    try self.b.sealBlock(keep_blk);
    if (rhs) |unused| try self.dropValue(unused);
    try self.b.store64(out_slot, tag_v, 0);
    if (kept != typeck.TY_VOID and kept != typeck.TY_ERROR) {
        const value = try self.emitLoadTyped(res_ptr, 8, kept);
        try self.emitStoreTyped(out_slot, 8, kept, value);
    }
    try self.b.jump(merge_blk);

    self.b.switchToBlock(merge_blk);
    try self.b.sealBlock(merge_blk);
    return .{ .kind = .agg_ptr, .ty = out_res_ty, .val = out_slot };
}

fn readExact(self: *FnLowerer, node: NodeIndex, reader: Val, place: ?LvalueAddr, arg: NodeIndex) anyerror!Val {
    const b = &self.b;
    const indirect = reader.kind == .scalar and !self.tctx.isFatDyn(reader.ty) and self.tctx.derefType(reader.ty) != reader.ty;
    const ty = if (indirect) self.tctx.derefType(reader.ty) else reader.ty;
    const source = if (indirect) reader.val else if (place) |lv| lv.ptr else (try self.referenceValue(reader, true)).val;
    var dest = try self.readDestination(arg, false);
    const result = try self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
    const offset = self.allocVarId();
    const zero = try b.constU64(0);
    const head = try b.createBlock();
    const body = try b.createBlock();
    const fail = try b.createBlock();
    const report = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(offset, b.current_block, zero);
    try b.jump(head);
    b.switchToBlock(head);
    const pos = try b.readVar(offset, head);
    try b.branch(try b.cmp(.cmp_ult, pos, dest.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    dest.val = try b.gep(dest.val, pos, 1);
    dest.len = try b.sub(dest.len, pos);
    const base = self.tctx.derefAll(ty);
    const step = if (isTcpStream(self, base))
        try self.fdReadBuffer(try @import("stdlib.zig").netWord(self, reader, base), dest)
    else
        try self.readFromPlace(source, ty, dest);
    const n = try b.load64(step.val, 8);
    const failed = try b.load64(step.val, 0);
    try b.writeVar(offset, b.current_block, try b.select(.u64, failed, pos, try b.add(pos, n)));
    try b.branch(try b.bitOr(failed, try b.cmp(.cmp_eq, n, zero)), fail, head);
    b.switchToBlock(fail);
    try b.sealBlock(fail);
    const code = try b.select(.u64, failed, n, try b.constU64(FnLowerer.invalid_data_code - 1));
    try b.branch(try b.cmp(.cmp_eq, code, try b.constU64(FnLowerer.interrupted_code)), head, report);
    try b.sealBlock(head);
    b.switchToBlock(report);
    try b.sealBlock(report);
    try b.store64(result.val, try b.constU64(1), 0);
    try b.store64(result.val, code, 8);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    if (reader.kind == .slice and place == null) {
        if (self.lookupLocal(try self.localPathSym(node))) |local| {
            if (local.kind == .slice_var) {
                try b.writeVar(local.slot_a, done, try b.load64(source, 0));
                try b.writeVar(local.slot_b, done, try b.load64(source, 8));
            }
        }
    }
    return result;
}

test {
    _ = @import("swarm2_tests.zig");
    _ = @import("swarm21c_tests.zig");
}

// Stop at the first non-ASCII byte, or the first Unicode scalar in the supplied set.
fn scanBytes(self: *FnLowerer, view: Val, chars: ?Val) anyerror!Val {
    const b = &self.b;
    const check = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    const index = self.allocVarId();
    try b.writeVar(index, b.current_block, try b.constU64(0));
    try b.jump(check);
    b.switchToBlock(check);
    const i = try b.readVar(index, check);
    const more = try b.cmp(.cmp_ult, i, view.len);
    try b.branch(more, body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const ptr = try b.gep(view.val, i, 1);
    if (chars) |set| {
        const scalar = try self.readScalarAt(ptr);
        const hit = try self.sequenceContains(set, typeck.TY_CHAR, scalar.ch);
        try b.writeVar(index, b.current_block, try b.add(i, scalar.width));
        try b.branch(hit.val, done, check);
    } else {
        try b.writeVar(index, body, try b.add(i, try b.constU64(1)));
        try b.branch(try b.cmp(.cmp_ult, try b.load8(ptr, 0), try b.constU64(128)), check, done);
    }
    try b.sealBlock(check);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (chars != null) more else try b.cmp(.cmp_eq, i, view.len) };
}

// In a fallible initializer the next call can constrain the array through
// a local callable's bound inputs, which free-function lookup cannot see.
fn arrayConversionHint(self: *FnLowerer, call: NodeIndex, hint: TypeId, source: TypeId) !TypeId {
    const tc = self.tctx;
    const ok = if (tc.types.items(.tag)[hint] == .result_ty) tc.types.items(.a)[hint] else hint;
    if (ok != typeck.TY_ERROR) return hint;
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    // Nodes are emitted in postorder. Only consider a direct initializer
    // chain and statements in the same enclosing block.
    var init = call;
    for (call + 1..tags.len) |i| {
        const node: NodeIndex = @intCast(i);
        switch (tags[i]) {
            .expr_try, .expr_paren, .expr_method_call => if (lhs[i] == init) {
                init = node;
            },
            .stmt_let => {
                const info = a.letInfo(node);
                if (info.init_expr != init) continue;
                const sym = try self.bindingSym(info.pat);
                if (sym == .empty) return hint;
                for (i + 1..tags.len) |j| {
                    if (tags[j] != .expr_block) continue;
                    const stmts = a.extra_data.items[lhs[j]..a.nodes.items(.rhs)[j]];
                    const index = std.mem.indexOfScalar(NodeIndex, stmts, node) orelse continue;
                    const rest = stmts[index + 1 ..];
                    if (try self.inferLocalUses(sym, .other, rest, &.{})) |ty| {
                        if (tc.types.items(.tag)[ty] == .array) return ty;
                    }
                    for (rest) |stmt| {
                        if (tags[stmt] == .stmt_let and try self.bindingSym(a.letInfo(stmt).pat) == sym) break;
                        if (tags[stmt] != .stmt_expr and tags[stmt] != .stmt_expr_semi) continue;
                        const use = lhs[stmt];
                        if (tags[use] != .expr_call) continue;
                        const local = self.lookupLocal(try self.localPathSym(lhs[use])) orelse continue;
                        const ty = tc.derefAll(local.ty);
                        const start = tc.types.items(.a)[ty];
                        for (a.callArgs(use), 0..) |arg, k| {
                            if (try self.localPathSym(arg) != sym) continue;
                            const input = switch (tc.types.items(.tag)[ty]) {
                                .closure_ty => blk: {
                                    const record = &self.out.closures.items[start];
                                    if (k >= record.bound_inputs.len) continue;
                                    if (record.bound_inputs[k] != typeck.TY_ERROR) break :blk record.bound_inputs[k];
                                    if (record.parse_target != null or tc.types.items(.tag)[source] != .vec_ty) continue;
                                    const ast = record.macro_ast orelse &self.ws.files.items(.ast)[record.file_id];
                                    const params = ast.closureInfo(record.node);
                                    if (k >= params.param_count) continue;
                                    const pat = params.param_pairs[2 * k];
                                    if (ast.nodes.items(.tag)[pat] != .pat_slice) continue;
                                    const pats = ast.extra_data.items[ast.nodes.items(.lhs)[pat]..ast.nodes.items(.rhs)[pat]];
                                    for (pats) |p| {
                                        if (ast.nodes.items(.tag)[p] == .pat_rest) break;
                                    } else return tc.internArray(self.gpa, tc.types.items(.a)[source], @intCast(pats.len));
                                    continue;
                                },
                                .fn_ptr => if (k < tc.types.items(.b)[ty]) tc.extra_types.items[start + 1 + k] else continue,
                                else => continue,
                            };
                            if (tc.types.items(.tag)[input] == .array) return input;
                        }
                    }
                    return hint;
                }
                return hint;
            },
            else => {},
        }
    }
    return hint;
}

fn yieldAndRetry(self: *FnLowerer, retry: ssa.BlockId) !void {
    const os = self.ws.files.items(.ast)[self.file_id].cfg_env.target_os;
    if (std.mem.eql(u8, os, "macos") or std.mem.eql(u8, os, "linux")) {
        const sym = try self.out.module.internExternSym(self.gpa, "sched_yield");
        _ = try self.b.callIndirect(try self.b.externAddr(sym), .u64, &.{});
    }
    try self.b.jump(retry);
    try self.b.sealBlock(retry);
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
