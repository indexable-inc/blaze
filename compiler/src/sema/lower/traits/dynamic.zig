const emitCall = @import("../call/abi.zig").emitCall;
const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const SymId = root.SymId;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const FnId = root.FnId;
const NONE = root.NONE;
const MonoFnSpec = root.MonoFnSpec;
const max_params = root.max_params;
const VtableKey = root.VtableKey;
const Val = root.Val;
const appendRuntimeHelper = root.appendRuntimeHelper;
const computeFnAbiFromSpec = root.computeFnAbiFromSpec;
const FnLowerer = root.FnLowerer;
const receiverItem = FnLowerer.receiverItem;
const resolveFnSpec = @import("mono.zig").resolveFnSpec;
const ensureMonoFn = @import("mono.zig").ensureMonoFn;

pub fn readSpec(self: *FnLowerer) !MonoFnSpec {
    var spec = MonoFnSpec{
        .kind = .runtime_helper,
        .item_id = NONE,
        .file_id = self.file_id,
        .self_ty = typeck.TY_U8,
        .param_len = 2,
        .ret_ty = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, try self.tctx.internIoError(self.gpa)),
    };
    spec.params[0] = .{ .name = .empty, .ty = try self.tctx.internRef(self.gpa, typeck.TY_U8, true), .is_self = true, .self_is_ref = true };
    spec.params[1] = .{ .name = .empty, .ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, typeck.TY_U8), true), .is_self = false, .self_is_ref = false };
    return spec;
}

pub fn readOwner(self: *FnLowerer, ty: TypeId) !SymId {
    if (self.tctx.structNameSym(ty)) |sym| return sym;
    const item = receiverItem(self.tctx, ty);
    if (item == NONE) return error.UnsupportedConstruct;
    return self.res.items.items(.name)[item];
}

pub fn readImpl(self: *FnLowerer, ty: TypeId, owner: SymId, spec: *const MonoFnSpec) anyerror!FnId {
    const method = self.ws.interner.lookup("read") orelse return error.UnknownFunction;
    const item = self.lookupReceiverMethod(ty, owner, method) orelse return error.UnknownFunction;
    const id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
    const actual = self.out.fn_specs.items[id];
    if (actual.param_len != 2 or !actual.params[0].self_is_ref or actual.params[1].ty != spec.params[1].ty or
        actual.ret_ty != spec.ret_ty) return error.UnsupportedConstruct;
    return id;
}

fn dynIteratorFn(self: *FnLowerer, ty: TypeId, item: TypeId) anyerror!FnId {
    const name = "__blaze_dyn_iter_next";
    const id = try appendRuntimeHelper(self.gpa, self.out, .{ .name = name }, 2, .void);
    var child = try self.helperBody(id, ty, name, &.{ .ptr, .ptr });
    defer child.deinit();
    const b = &child.b;
    const dest = try b.param(0);
    const source = Val{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, ty, true), .val = try b.param(1) };
    b.switchToBlock(child.body_entry);
    const option = try self.tctx.internOption(self.gpa, item);
    const result = switch (self.tctx.types.items(.tag)[ty]) {
        .vec_ty => (try child.iteratorMethod(source, "next", &.{}, option)) orelse return error.UnsupportedConstruct,
        .range_ty => blk: {
            if (self.tctx.rangeKind(ty) != .exclusive) return error.UnsupportedConstruct;
            var range = (try child.iteratorSource(source, false)) orelse return error.UnsupportedConstruct;
            range.borrow = false;
            const next = try child.consumeIterator(range, .next, option);
            const step = try b.load64(next.val, 0);
            if (item == typeck.TY_U128 or item == typeck.TY_I128) {
                const lo = try child.emitLoadTyped(source.val, 0, item);
                const advanced = try child.wideBinary(.plus, lo, .{ .kind = .int128, .ty = item, .val = step, .len = try b.constU64(0) });
                try child.emitStoreTyped(source.val, 0, item, advanced);
            } else {
                // Scalar range endpoints occupy a word even for narrow integers.
                try b.store64(source.val, try b.add(range.source.val, step), 0);
            }
            break :blk next;
        },
        else => try child.pollIterator((try child.iteratorSource(source, false)) orelse return error.UnsupportedConstruct),
    };
    if (result.ty != option) return error.UnsupportedConstruct;
    try child.emitStoreTyped(dest, 0, option, result);
    return child.finishHelperBody(id, null);
}

pub fn dynReadFn(self: *FnLowerer, ty: TypeId) anyerror!FnId {
    const fd = self.readableFd(ty);
    const spec = try self.readSpec();
    if (!fd and ty != typeck.TY_SLICE_U8 and self.tctx.io_repeat != ty) {
        const owner = try self.readOwner(ty);
        const sym = self.ws.interner.get(owner);
        if (!std.mem.eql(u8, sym, "$std::io::BufReader") and !std.mem.eql(u8, sym, "$std::io::Take")) {
            return self.readImpl(ty, owner, &spec);
        }
    }
    const name: []const u8 = if (fd) "__blaze_dyn_read_fd" else "__blaze_dyn_read_buffer";
    const abi = try computeFnAbiFromSpec(self.tctx, NONE, NONE, &spec);
    const id = try appendRuntimeHelper(self.gpa, self.out, .{ .name = name }, abi.ssa_param_count, abi.ssa_ret_type);
    var child = try self.helperBody(id, ty, name, &.{ .ptr, .ptr, .ptr, .u64 });
    defer child.deinit();
    const b = &child.b;
    const dest = try b.param(0);
    const source = try b.param(1);
    const buffer = Val{ .kind = .slice, .ty = spec.params[1].ty, .val = try b.param(2), .len = try b.param(3) };
    b.switchToBlock(child.body_entry);
    const result = try child.readFromPlace(source, ty, buffer);
    try child.emitStoreTyped(dest, 0, spec.ret_ty, result);
    return child.finishHelperBody(id, null);
}

pub fn virtualMethods(self: *FnLowerer, ty: TypeId) ![]const ItemId {
    const inner = self.tctx.derefAll(ty);
    const encoded = self.tctx.types.items(.b)[inner];
    if (encoded == 0 or self.tctx.dynTraitSym(inner) == self.ws.interner.lookup("Iterator"))
        return error.UnsupportedConstruct;
    const slots = self.res.virtual_methods.get(encoded - 1) orelse return &.{};
    return slots.items;
}

const selection = @import("selection.zig");
const ti = @import("../../trait_index.zig");

pub const dynImpl = selection.dynImpl;

pub const DynOverrides = std.AutoHashMapUnmanaged(struct { trait: ItemId, name: SymId }, ItemId);

pub fn collectDynOverrides(self: *FnLowerer, concrete: TypeId, trait: ItemId, overrides: *DynOverrides) !void {
    const implementation = self.dynImpl(concrete, trait) orelse {
        // The flattened slot walk checks every contributing ancestor.
        const parents = self.res.trait_supertraits.get(trait) orelse return error.UnsupportedConstruct;
        for (parents.items) |parent| {
            const slots = self.res.virtual_methods.get(parent) orelse continue;
            if (slots.items.len != 0) return;
        }
        return error.UnsupportedConstruct;
    };
    const file = implementation.file_id;
    const tree = &self.ws.files.items(.ast)[file];
    for (tree.implInfo(implementation.impl_node).members) |member| {
        if (tree.nodes.items(.tag)[member] != .item_fn) continue;
        const id = self.res.item_by_node.get(.{ .file = file, .node = member }) orelse continue;
        try overrides.put(self.gpa, .{ .trait = trait, .name = self.res.items.items(.name)[id] }, id);
    }
}

const vtable_magic: u32 = 0x425A5654;
const vtable_tail_bytes = 16;

fn dynDropInPlaceFn(self: *FnLowerer, concrete: TypeId) anyerror!FnId {
    const name = "__blaze_dyn_drop_in_place";
    const id = try appendRuntimeHelper(self.gpa, self.out, .{ .name = name }, 1, .void);
    var child = try self.helperBody(id, concrete, name, &.{.ptr});
    defer child.deinit();
    const raw = try child.b.param(0);
    child.b.switchToBlock(child.body_entry);
    if (self.mayNeedDrop(concrete)) {
        const val = if (self.tctx.isAggregate(concrete))
            Val{ .kind = .agg_ptr, .ty = concrete, .val = raw }
        else
            try child.emitLoadTyped(raw, 0, concrete);
        try child.dropValue(val);
    }
    return child.finishHelperBody(id, null);
}

// Keep slot zero at the table address. The str_ptr extent includes the
// destructor relocation so reachability follows it along with the methods.
fn addVtableWithMeta(self: *FnLowerer, callees: []const FnId, concrete: TypeId) !struct { offset: u32, byte_len: u32 } {
    const drop = try dynDropInPlaceFn(self, concrete);
    const module = &self.out.module;
    const start = try module.addVtable(self.gpa, callees);
    if (module.rodata.items.len > NONE - vtable_tail_bytes) return error.RodataTooLarge;
    _ = try module.addVtable(self.gpa, &.{drop});
    const layout = self.tctx.layoutOf(concrete);
    var tail: [12]u8 = undefined;
    std.mem.writeInt(u32, tail[0..4], vtable_magic, .little);
    std.mem.writeInt(u32, tail[4..8], layout.size, .little);
    std.mem.writeInt(u32, tail[8..12], layout.@"align", .little);
    try module.rodata.appendSlice(self.gpa, &tail);
    return .{ .offset = start, .byte_len = @intCast(module.rodata.items.len - start) };
}

fn relativeTarget(self: *FnLowerer, entry: ValueId) !ValueId {
    const b = &self.b;
    const shift = try b.constU64(32);
    const delta = try b.asr(try b.shl(try b.load32(entry, 0), shift), shift);
    return b.gep(entry, delta, 1);
}

pub fn dropDynObject(self: *FnLowerer, value: Val) anyerror!void {
    const trait_ty = self.tctx.derefAll(value.ty);
    const sym = self.tctx.dynTraitSym(value.ty) orelse return error.UnsupportedConstruct;
    const name = self.ws.interner.get(sym);
    const read = std.mem.eql(u8, name, "std::io::Read") or
        (std.mem.eql(u8, name, "Read") and self.res.traitMethods(sym).len == 0);
    const iterator = self.tctx.dynIteratorItem(self.ws, value.ty) != null;
    const count: u32 = if (read or iterator) 1 else @intCast((try self.virtualMethods(value.ty)).len);
    const b = &self.b;
    const done = try b.createBlock();
    if (!iterator and (read or count == 0 or self.opts.collect_errors > 1)) {
        const check = try b.createBlock();
        const invoke = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ne, value.len, try b.constU64(0)), check, done);
        b.switchToBlock(check);
        try b.sealBlock(check);
        const entry = try b.gep(value.len, try b.constU64(count), 4);
        try b.branch(try b.cmp(.cmp_eq, try b.load32(entry, 4), try b.constU64(vtable_magic)), invoke, done);
        b.switchToBlock(invoke);
        try b.sealBlock(invoke);
        _ = try emitCall(b, .{ .indirect = try relativeTarget(self, entry) }, .void, &.{value.val});
        try b.jump(done);
    } else {
        // Neither lazy tables nor iter.zig's single-slot tables guarantee a
        // trailer. Snapshot before lowering destructors can grow the cache.
        const Candidate = struct { offset: u32, len: u32, ty: TypeId };
        var tables: std.ArrayList(Candidate) = .empty;
        defer tables.deinit(self.gpa);
        var lazy: std.AutoHashMapUnmanaged(u32, void) = .empty;
        defer lazy.deinit(self.gpa);
        if (!iterator) {
            const trait_item = self.tctx.types.items(.b)[trait_ty] - 1;
            for (self.out.lazy_vtables.items) |vt| {
                if (vt.trait_item != trait_item) continue;
                try lazy.put(self.gpa, vt.rodata_start, {});
                try tables.append(self.gpa, .{ .offset = vt.rodata_start, .len = vt.items_len * 4, .ty = vt.concrete_ty });
            }
        }
        var it = self.out.vtable_cache.iterator();
        while (it.next()) |entry| {
            const offset = entry.value_ptr.*;
            if (entry.key_ptr.trait_ty != trait_ty or lazy.contains(offset)) continue;
            try tables.append(self.gpa, .{ .offset = offset, .len = count * 4 + vtable_tail_bytes, .ty = entry.key_ptr.concrete_ty });
        }
        for (tables.items) |table| {
            if (!self.mayNeedDrop(table.ty)) continue;
            const invoke = try b.createBlock();
            const next = try b.createBlock();
            const address = try b.strPtr(table.offset, table.len);
            try b.branch(try b.cmp(.cmp_eq, value.len, address), invoke, next);
            b.switchToBlock(invoke);
            try b.sealBlock(invoke);
            _ = try b.call(try dynDropInPlaceFn(self, table.ty), .void, &.{value.val});
            try b.jump(done);
            b.switchToBlock(next);
            try b.sealBlock(next);
        }
        try b.jump(done);
    }
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub fn coerceToDynTrait(self: *FnLowerer, v: Val, target_ty: TypeId) anyerror!Val {
    const trait_sym = self.tctx.dynTraitSym(target_ty) orelse return error.UnsupportedConstruct;
    if (v.kind == .dyn_obj) {
        if (self.tctx.derefAll(v.ty) != self.tctx.derefAll(target_ty)) return error.UnsupportedConstruct;
        return .{ .kind = .dyn_obj, .ty = target_ty, .val = v.val, .len = v.len };
    }
    const concrete = self.tctx.derefType(v.ty);
    // A place containing an erased object points at both words. A concrete
    // Box<T> already carries the heap address expected by T’s methods.
    if (self.tctx.isFatDyn(v.ty) or self.tctx.isFatDyn(concrete)) {
        const pair_ty = if (self.tctx.isFatDyn(v.ty)) v.ty else concrete;
        if (self.tctx.derefAll(pair_ty) != self.tctx.derefAll(target_ty)) return error.UnsupportedConstruct;
        return self.emitLoadTyped(v.val, 0, target_ty);
    }
    if (self.tctx.types.items(.tag)[target_ty] == .box_ty and
        (v.kind != .scalar or self.tctx.types.items(.tag)[v.ty] != .box_ty or self.tctx.types.items(.b)[v.ty] != self.tctx.types.items(.b)[target_ty]))
        return error.UnsupportedConstruct;
    if (v.kind != .agg_ptr and (v.kind != .scalar or concrete == v.ty)) return error.UnsupportedConstruct;
    const trait_name = self.ws.interner.get(trait_sym);
    const is_read = std.mem.eql(u8, trait_name, "std::io::Read") or (std.mem.eql(u8, trait_name, "Read") and self.res.traitMethods(trait_sym).len == 0);
    if (is_read and concrete != typeck.TY_SLICE_U8 and self.tctx.types.items(.tag)[concrete] == .ref_mut)
        return self.coerceToDynTrait(try self.emitLoadTyped(v.val, 0, concrete), target_ty);
    const key = VtableKey{ .concrete_ty = concrete, .trait_ty = self.tctx.derefAll(target_ty) };
    const iterator_item = self.tctx.dynIteratorItem(self.ws, target_ty);
    const special = is_read or iterator_item != null;
    const methods: []const ItemId = if (special) &.{} else try self.virtualMethods(target_ty);
    if (self.out.vtable_cache.get(key)) |offset| {
        const count: usize = if (special) 1 else methods.len;
        return .{ .kind = .dyn_obj, .ty = target_ty, .val = v.val, .len = try self.b.strPtr(offset, @intCast(count * 4 + vtable_tail_bytes)) };
    }
    const table = blk: {
        if (special) {
            const callee = if (iterator_item) |item| try dynIteratorFn(self, concrete, item) else try self.dynReadFn(concrete);
            break :blk try addVtableWithMeta(self, &.{callee}, concrete);
        }
        if (methods.len == 0) break :blk try addVtableWithMeta(self, &.{}, concrete);
        const trait_item = self.tctx.types.items(.b)[key.trait_ty] - 1;
        var overrides: DynOverrides = .empty;
        defer overrides.deinit(self.gpa);
        // Scope completed override sets to this vtable. Repeated slots of
        // the same trait share selection, even across supertrait diamonds.
        const checked = try self.gpa.create(ti.GoalCache);
        defer self.gpa.destroy(checked);
        checked.* = .{};
        try collectOnce(self, concrete, trait_item, &overrides, checked);
        const callees = try self.gpa.alloc(FnId, methods.len);
        defer self.gpa.free(callees);
        for (methods, callees) |declaration, *callee| {
            const method = self.res.items.items(.name)[declaration];
            const slot_trait = self.res.virtual_method_trait.get(declaration) orelse trait_item;
            try collectOnce(self, concrete, slot_trait, &overrides, checked);
            const item = overrides.get(.{ .trait = slot_trait, .name = method }) orelse default: {
                const tree = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[declaration]];
                if (tree.fnInfo(self.res.items.items(.ast_node)[declaration]).body == parser.null_node)
                    return error.UnsupportedConstruct;
                break :default declaration;
            };
            callee.* = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, concrete, @splat(typeck.TY_ERROR));
        }
        break :blk try addVtableWithMeta(self, callees, concrete);
    };
    try self.out.vtable_cache.put(self.gpa, key, table.offset);
    return .{ .kind = .dyn_obj, .ty = target_ty, .val = v.val, .len = try self.b.strPtr(table.offset, table.byte_len) };
}

pub fn emitDynCall(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!Val {
    return self.emitDynCallPrepared(recv, name, args, null);
}

pub fn emitDynCallPrepared(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex, prepared: ?Val) anyerror!Val {
    const trait_sym = self.tctx.dynTraitSym(recv.ty) orelse return error.UnsupportedConstruct;
    const trait_name = self.ws.interner.get(trait_sym);
    const is_read = std.mem.eql(u8, trait_name, "std::io::Read") or (std.mem.eql(u8, trait_name, "Read") and self.res.traitMethods(trait_sym).len == 0);
    var slot: u64 = 0;
    const spec = if (is_read) blk: {
        if (!std.mem.eql(u8, name, "read")) return error.UnknownFunction;
        break :blk try self.readSpec();
    } else blk: {
        const method = self.ws.interner.lookup(name) orelse return error.UnknownFunction;
        const item = for (try self.virtualMethods(recv.ty), 0..) |declaration, index| {
            if (self.res.items.items(.name)[declaration] != method) continue;
            slot = index;
            break declaration;
        } else return error.UnknownFunction;
        break :blk try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, item, typeck.TY_U8, @splat(typeck.TY_ERROR), @splat(0), false);
    };
    const argc = if (prepared != null) 1 else args.len;
    if (spec.param_len != argc + 1 or !spec.params[0].self_is_ref) return error.UnsupportedConstruct;
    const abi = try computeFnAbiFromSpec(self.tctx, spec.item_id, NONE, &spec);
    var eval_args: [max_params]Val = undefined;
    if (prepared) |value| {
        if (value.ty != spec.params[1].ty) return error.UnsupportedConstruct;
        eval_args[0] = value;
    } else if (is_read) {
        eval_args[0] = try self.readDestination(args[0], false);
    } else {
        for (args, 0..) |node, i|
            eval_args[i] = try @import("../call/construct.zig").lowerOperand(self, node, spec.params[i + 1].ty, .virtual);
    }
    // Each signed PIC relocation is relative to its own slot.
    const entry = try self.b.gep(recv.len, try self.b.constU64(slot), 4);
    const addr = try relativeTarget(self, entry);
    const data = Val{ .kind = .scalar, .ty = spec.params[0].ty, .val = recv.val };
    return self.emitAbiCall(spec, abi, addr, data, eval_args[0..argc]);
}

fn collectOnce(self: *FnLowerer, concrete: TypeId, trait: ItemId, overrides: *DynOverrides, cache: *ti.GoalCache) !void {
    const goal = ti.Goal{ .trait = self.res.items.items(.name)[trait], .self_shape_hash = concrete, .arg_shape_hash = trait };
    if (cache.get(goal) != null) {
        selection.hits.cached += 1;
        return;
    }
    try self.collectDynOverrides(concrete, trait, overrides);
    cache.put(goal, .{ .found = trait });
}
