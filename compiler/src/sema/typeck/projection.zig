const std = @import("std");
const Allocator = std.mem.Allocator;
const parser = @import("../../front/parser/mod.zig");
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
const types_mod = @import("types.zig");
const SymId = types_mod.SymId;
const ItemId = types_mod.ItemId;
const FileId = types_mod.FileId;
const NodeIndex = types_mod.NodeIndex;
const TypeId = types_mod.TypeId;
const TY_USIZE = types_mod.TY_USIZE;
const TY_ERROR = types_mod.TY_ERROR;
const TY_CHAR = types_mod.TY_CHAR;
const TypeSubst = types_mod.TypeSubst;
const context_mod = @import("context.zig");
const TypeContext = context_mod.TypeContext;
const nodes_mod = @import("nodes.zig");
const resolveTypeNodeWithSubst = nodes_mod.resolveTypeNodeWithSubst;

pub fn iteratorItem(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, receiver: TypeId) Allocator.Error!TypeId {
    const base = ctx.derefAll(receiver);
    return try projectAssociatedType(gpa, ws, res, ctx, base, try ws.interner.intern(gpa, "Iterator"), "Item");
}

pub fn associatedTypeRhs(ws: *const workspace.Workspace, fi: FileId, impl_node: NodeIndex, name: []const u8) ?NodeIndex {
    const ast = &ws.files.items(.ast)[fi];
    for (ast.implInfo(impl_node).members) |member| {
        if (ast.nodes.items(.tag)[member] != .item_type_alias) continue;
        const tok = ast.nodes.items(.lhs)[member];
        if (std.mem.eql(u8, name, resolve.tokText(ws.files.items(.src)[fi], &ws.files.items(.lexed)[fi], tok)))
            return ast.nodes.items(.rhs)[member];
    }
    return null;
}

/// The blanket parameter denotes the whole receiver, including any type arguments.
pub fn blanketSubst(res: *const resolve.ResolveResult, ctx: *const TypeContext, item: ItemId, ty: TypeId) TypeSubst {
    var bindings = TypeSubst{ .self_ty = ty, .self_owner_sym = ctx.structNameSym(ty) orelse .empty };
    bindings.setItemScope(res, item);
    bindings.add(res.items.items(.owner_type)[item], ty);
    return bindings;
}

pub fn projectAssociatedType(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, ty: TypeId, trait: SymId, name: []const u8) Allocator.Error!TypeId {
    if (ty == TY_ERROR or ctx.alias_depth >= 64) return TY_ERROR;
    // Synthetic iterators have no impl alias to resolve for I::Item.
    if (std.mem.eql(u8, name, "Item") and (trait == .empty or
        std.mem.eql(u8, ws.interner.get(trait), "Iterator") or
        std.mem.eql(u8, ws.interner.get(trait), "IntoIterator")))
    {
        const base = ctx.derefAll(ty);
        const tag = ctx.types.items(.tag)[base];
        if (ctx.dynIteratorItem(ws, base)) |item| return item;
        if (tag == .range_ty or (tag == .vec_ty and ctx.types.items(.b)[base] == 1)) return ctx.types.items(.a)[base];
        if (ctx.structNameSym(base)) |owner| {
            const repr = ws.interner.get(owner);
            if (std.mem.eql(u8, repr, "$std::str::Chars")) return TY_CHAR;
            if (std.mem.eql(u8, repr, "$std::str::CharIndices")) return ctx.internTuple(gpa, &.{ TY_USIZE, TY_CHAR });
            if (std.mem.eql(u8, repr, "$std::iter::Peekable")) {
                const cached = ctx.lookupStructFieldByIndex(base, 2) orelse return TY_ERROR;
                return ctx.types.items(.a)[cached.ty];
            }
        }
    }
    ctx.alias_depth += 1;
    defer ctx.alias_depth -= 1;
    if (try projectConcreteType(gpa, ws, res, ctx, ty, trait, name)) |result| return result;
    const sym = ws.interner.lookup(name) orelse return TY_ERROR;
    const alias = res.lookupBlanket(sym, if (trait == .empty) null else trait) orelse return TY_ERROR;
    if (res.items.items(.kind)[alias] != .type_alias) return TY_ERROR;
    const fi = res.items.items(.file_id)[alias];
    const rhs = ws.files.items(.ast)[fi].nodes.items(.rhs)[res.items.items(.ast_node)[alias]];
    if (rhs == parser.null_node) return TY_ERROR;
    const bindings = blanketSubst(res, ctx, alias, ty);
    return try resolveTypeNodeWithSubst(gpa, ws, res, ctx, fi, rhs, &bindings);
}

// Check every reference layer against its own impl. The bound on the
// referent may differ from the trait being projected.
fn satisfiesImplBound(ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *const TypeContext, ty: TypeId, bound: SymId, depth: usize) bool {
    if (bound == .empty) return true;
    if (depth >= 64 or ty == TY_ERROR) return false;
    const tag = ctx.types.items(.tag)[ty];
    const id = ctx.types.items(.a)[ty];
    switch (tag) {
        .struct_ty => return res.hasItemTraitImpl(ctx.structs.items(.item_id)[id], bound),
        .enum_ty => return res.hasItemTraitImpl(ctx.enums.items(.item_id)[id], bound),
        .ref_imm, .ref_mut => {
            var next = res.first_ref_impl[@intFromBool(tag == .ref_mut)];
            while (next) |index| {
                const row = res.trait_impls.items[index];
                next = row.next_for_owner;
                if (row.trait_name != bound) continue;
                if (satisfiesImplBound(ws, res, ctx, id, row.blanket_bound orelse continue, depth + 1)) return true;
            }
            return false;
        },
        else => return res.hasTraitImpl(ws.interner.lookup(ctx.builtinOwner(ty) orelse return false) orelse return false, bound),
    }
}

fn projectConcreteType(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, concrete: TypeId, trait: SymId, name: []const u8) Allocator.Error!?TypeId {
    // A reference impl binds its parameter to the referent, while Self
    // remains the reference. Resolve the actual RHS under both bindings.
    const tag = ctx.types.items(.tag)[concrete];
    var projected: ?TypeId = null;
    if (tag == .ref_imm or tag == .ref_mut) {
        const inner = ctx.types.items(.a)[concrete];
        var next = res.first_ref_impl[@intFromBool(tag == .ref_mut)];
        while (next) |index| {
            const row = res.trait_impls.items[index];
            next = row.next_for_owner;
            if (trait != .empty and trait != row.trait_name) continue;
            const rhs = associatedTypeRhs(ws, row.file_id, row.impl_node, name) orelse continue;
            const bound = row.blanket_bound orelse continue;
            if (!satisfiesImplBound(ws, res, ctx, inner, bound, ctx.alias_depth)) continue;
            if (rhs == parser.null_node or projected != null) return TY_ERROR;
            var bindings = TypeSubst{ .scope = row.scope, .self_ty = concrete };
            bindings.add(row.self_type, inner);
            projected = try resolveTypeNodeWithSubst(gpa, ws, res, ctx, row.file_id, rhs, &bindings);
        }
    }
    // Concrete reference impls are indexed by the referent declaration.
    const reference = tag == .ref_imm or tag == .ref_mut;
    const base = if (reference) ctx.derefType(concrete) else concrete;
    const nominal = ctx.builtinOwner(base) == null and ctx.nominalSubst(base) != null;
    const owner = if (nominal)
        ctx.structNameSym(base) orelse return projected
    else
        ws.interner.lookup(ctx.builtinOwner(base) orelse return projected) orelse return projected;
    var cursor = if (nominal) blk: {
        const index = ctx.types.items(.a)[base];
        const item = if (ctx.types.items(.tag)[base] == .struct_ty)
            ctx.structs.items(.item_id)[index]
        else
            ctx.enums.items(.item_id)[index];
        break :blk res.first_impl.get(item);
    } else res.first_builtin_impl.get(owner);
    while (cursor) |i| {
        const row = res.trait_impls.items[i];
        cursor = row.next_for_owner;
        if (trait != .empty and row.trait_name != trait) continue;
        const fi = row.file_id;
        if (associatedTypeRhs(ws, fi, row.impl_node, name)) |rhs| {
            var bindings = if (nominal) ctx.nominalSubst(base).?.* else TypeSubst{};
            bindings.scope = row.scope;
            bindings.self_ty = concrete;
            bindings.self_owner_sym = owner;
            const ast = &ws.files.items(.ast)[fi];
            const target = ast.implInfo(row.impl_node).self_ty;
            if ((ast.nodes.items(.tag)[target] == .ty_ref) != reference) continue;
            if (reference and try resolveTypeNodeWithSubst(gpa, ws, res, ctx, fi, target, &bindings) != concrete) continue;
            if (rhs == parser.null_node or projected != null) return TY_ERROR;
            projected = try resolveTypeNodeWithSubst(gpa, ws, res, ctx, fi, rhs, &bindings);
        }
    }
    return projected;
}
