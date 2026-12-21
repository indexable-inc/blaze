const lower = @import("../../../lower.zig");
const lower_traits = @import("../../traits.zig");
const ensureMonoFn = lower.ensureMonoFn;
const appendRuntimeHelper = lower.appendRuntimeHelper;
const std = lower.std;
const ssa = lower.ssa;
const resolve = lower.resolve;
const typeck = lower.typeck;
const SymId = lower.SymId;
const ItemId = lower.ItemId;
const FnId = lower.FnId;
const NONE = lower.NONE;
const MonoFnSpec = lower.MonoFnSpec;
const LoweredModule = lower.LoweredModule;
const Wave = @import("wave.zig").Wave;
const Slot = @import("wave.zig").Slot;
const computeFnAbiFromSpec = @import("functions.zig").computeFnAbiFromSpec;
const published = LoweredModule.published;

fn registerResolved(self: *Wave, key: lower.MonoKey, spec: *const MonoFnSpec) !FnId {
    const out = self.out;
    const a = self.gpa;
    const item = key.item_id;
    const name = self.res.items.items(.name)[item];
    const id: FnId = @intCast(out.fn_abis.items.len);
    const entry = try out.mono_map.getOrPut(a, key);
    if (entry.found_existing) return entry.value_ptr.*;
    entry.value_ptr.* = id;
    const abi = try computeFnAbiFromSpec(self.tc, item, id, spec);
    try out.module.functions.append(a, .{ .name = self.ws.interner.get(name) });
    try out.fn_abis.append(a, abi);
    spec.copyTo(try out.fn_specs.addOne(a));
    _ = try out.fn_by_item.getOrPutValue(a, item, id);
    if (self.res.items.items(.kind)[item] == .fn_def) _ = try out.fn_by_name.getOrPutValue(a, name, id);
    try out.work_queue.append(a, id);
    return id;
}

fn importType(self: *Wave, slot: *Slot, ty: lower.TypeId) !?lower.TypeId {
    const src = slot.source;
    if (ty < self.type_count) return ty;
    if (ty >= src.types.len) return null;
    const row = src.types.get(ty);
    if (row.tag == .dyn_trait or row.tag == .string_ty) {
        const name: SymId = @fromBackingInt(@intCast(row.a));
        const sym = if (row.a < slot.symbols_from.interner.first_local) name else try self.ws.interner.intern(self.gpa, slot.symbols_from.interner.get(name));
        if (row.tag == .string_ty) return try self.tc.internOwnedBuffer(self.gpa, sym);
        // Iterator encodes an associated type here, other traits a resolver item.
        if (src.dynIteratorItem(slot.symbols_from, ty)) |item_ty| {
            if (item_ty >= ty) return null;
            const mapped = try importType(self, slot, item_ty) orelse return null;
            self.tc.iterator_sym = sym;
            return try self.tc.internDynTrait(self.gpa, sym, mapped);
        }
        return try self.tc.internDynTrait(self.gpa, sym, if (row.b == 0) null else row.b - 1);
    }
    if (row.tag == .closure_ty) {
        const index = row.a -| slot.closure_start;
        if (row.a < slot.closure_start or index >= slot.closures.len or slot.closures[index].closure_ty != ty or slot.closure_ids[index] == typeck.TY_ERROR) return null;
        return slot.closure_ids[index];
    }
    if ((row.tag == .result_ty or row.tag == .map_ty) and row.a < ty and row.b < ty) {
        const left = try importType(self, slot, row.a) orelse return null;
        const right = try importType(self, slot, row.b) orelse return null;
        return try @import("../../../typeck/intern.zig").internRaw(self.tc, self.gpa, row.tag, left, right);
    }
    if ((row.tag == .option_ty or row.tag == .ref_imm or row.tag == .ref_mut or row.tag == .ptr_const or row.tag == .ptr_mut or row.tag == .box_ty) and row.a < ty and row.a >= self.type_count) {
        const inner = try importType(self, slot, row.a) orelse return null;
        return try @import("../../../typeck/intern.zig").internRaw(self.tc, self.gpa, row.tag, inner, row.b);
    }
    if (row.tag != .struct_ty and row.tag != .enum_ty)
        return self.tc.importLowerType(self.gpa, src, self.type_count, ty);

    // Recreate nominal instances by their declaration and arguments.
    // Never publish a worker's layout indices or anonymous structures.
    const item = if (row.tag == .struct_ty) src.structs.items(.item_id)[row.a] else src.enums.items(.item_id)[row.a];
    if (item >= self.res.items.len) {
        if (row.tag != .struct_ty) return null;
        for (std.enums.values(resolve.HostType)) |kind| if (src.hostType(kind) == ty) return try self.tc.internHost(self.gpa, self.ws, kind);
        const fields = src.structs.get(row.a);
        if (fields.field_len == 0) return null;
        const inner = src.fields.items(.ty)[fields.field_start + fields.field_len - 1];
        if (inner >= ty) return null;
        var host = typeck.GenericTypeKey{ .item_id = NONE };
        host.setTypeArg(0, inner);
        for (0..3) |kind| {
            host.const_args[0] = kind;
            if (src.generic_type_cache.get(host) != ty) continue;
            const mapped = try importType(self, slot, inner) orelse return null;
            return switch (kind) {
                0 => try self.tc.internBufReader(self.gpa, self.ws, mapped),
                1 => try self.tc.internTake(self.gpa, self.ws, mapped),
                2 => try self.tc.internBufWriter(self.gpa, self.ws, mapped),
                else => unreachable,
            };
        }
        return null;
    }
    var subst = if (row.tag == .struct_ty) src.structs.items(.subst)[row.a] else src.enums.items(.subst)[row.a];
    if (subst.aliases != null or subst.self_owner_sym != self.res.items.items(.name)[item]) return null;
    var key = typeck.GenericTypeKey{ .item_id = item };
    for (subst.args[0..subst.len], 0..) |arg, i| key.setTypeArg(i, arg);
    for (subst.const_args[0..subst.const_len], 0..) |arg, i| key.setConstArg(i, arg);
    if (src.generic_type_cache.get(key) != ty) return null;
    const interner = &slot.symbols_from.interner;
    for (subst.args[0..subst.len], 0..) |*arg, i| {
        if (arg.* >= ty) return null;
        arg.* = try importType(self, slot, arg.*) orelse return null;
        key.setTypeArg(i, arg.*);
    }
    for (subst.params[0..subst.len]) |*sym| if (sym.index() >= interner.first_local) {
        sym.* = try self.ws.interner.intern(self.gpa, interner.get(sym.*));
    };
    for (subst.const_params[0..subst.const_len]) |*sym| if (sym.index() >= interner.first_local) {
        sym.* = try self.ws.interner.intern(self.gpa, interner.get(sym.*));
    };
    subst.self_ty = typeck.TY_ERROR;
    return try typeck.instantiateGenericType(self.gpa, self.ws, self.res, self.tc, key, subst);
}

pub fn publish(self: *Wave, slot: *Slot) !bool {
    // A nonzero local origin keeps the builder from folding gep(0).
    // Preserve alignment when placing a worker's arena after earlier slots.
    const shift = std.mem.alignForward(u32, self.out.static_end -| self.static_start, 16);
    if (slot.static_end) |end| {
        if (end + shift > LoweredModule.static_capacity) return false;
        var needs_storage = false;
        for (slot.keys) |*key| switch (key.*) {
            .getter => |item| if (self.out.static_getter_fns.get(item)) |old| {
                key.* = .{ .known = old };
            } else {
                needs_storage = true;
            },
            .table => |table| if (self.out.const_rodata_cache.get(table.item)) |old| {
                if (old != .slice_getter) return false;
                key.* = .{ .known = old.slice_getter.fn_id };
            } else {
                needs_storage = true;
            },
            .known, .generated, .closure, .structural, .item, .helper, .cached => {},
        };
        if (!needs_storage) slot.static_end = null;
    }
    for (slot.tables) |*ref| {
        ref.key.concrete_ty = try importType(self, slot, ref.key.concrete_ty) orelse return false;
        ref.key.trait_ty = try importType(self, slot, ref.key.trait_ty) orelse return false;
    }
    for (slot.constants) |*entry| {
        const data = &entry.value.rodata;
        data.ty = try importType(self, slot, data.ty) orelse return false;
    }
    const first = self.out.closures.items.len;
    const src = slot.source;
    for (slot.closures, 0..) |*record, index| {
        if (record.macro_ast != null or record.subst.aliases != null or record.self_ty >= self.type_count or record.subst.self_ty >= self.type_count) return false;
        const prefix = slot.symbols_from.interner.first_local;
        for (record.use_aliases.items) |alias| {
            if (alias.name.index() >= prefix) return false;
            switch (alias.target) {
                .item => {},
                .builtin => |b| if (b.name.index() >= prefix or b.namespace.index() >= prefix) return false,
            }
        }
        for (record.subst.args[0..record.subst.len]) |ty| if (ty >= self.type_count) return false;
        for (record.local_glob_enums.items) |ty| if (ty >= self.type_count) return false;
        for (&record.bound_inputs) |*ty| ty.* = try importType(self, slot, ty.*) orelse return false;
        record.bound_output = try importType(self, slot, record.bound_output) orelse return false;
        if (record.parse_target) |target| {
            record.parse_target = try importType(self, slot, target) orelse return false;
            slot.closure_ids[index] = try self.tc.internClosure(self.gpa, @intCast(first + index), record.env_struct_ty);
            continue;
        }
        var names: [64]SymId = undefined;
        var types: [64]lower.TypeId = undefined;
        const n = record.captures.items.len;
        if (n > names.len) return false;
        const start = src.structs.items(.field_start)[src.types.items(.a)[record.env_struct_ty]];
        for (record.captures.items, 0..) |*capture, i| {
            capture.ty = try importType(self, slot, capture.ty) orelse return false;
            if (capture.name.index() >= slot.symbols_from.interner.first_local) capture.name = try self.ws.interner.intern(self.gpa, slot.symbols_from.interner.get(capture.name));
            names[i] = capture.name;
            types[i] = try importType(self, slot, src.fields.items(.ty)[start + i]) orelse return false;
        }
        record.env_struct_ty = try self.tc.createAnonStruct(self.gpa, try self.ws.interner.intern(self.gpa, "__closure_env"), names[0..n], types[0..n]);
        slot.closure_ids[index] = try self.tc.internClosure(self.gpa, @intCast(first + index), record.env_struct_ty);
    }
    for (slot.keys) |*discovery| switch (discovery.*) {
        .getter, .generated, .known, .helper, .cached => {},
        .table => |*key| {
            key.ty = try importType(self, slot, key.ty) orelse return false;
        },
        .structural => |*key| key.ty = try importType(self, slot, key.ty) orelse return false,
        .item => |*key| {
            if (self.sharedKey(key.*)) continue;
            key.self_ty = try importType(self, slot, key.self_ty) orelse return false;
            for (&key.type_args) |*ty| ty.* = try importType(self, slot, ty.*) orelse return false;
        },
        .closure => |*key| {
            if (key.closure_id >= slot.closure_start) key.closure_id = @intCast(first + (key.closure_id - slot.closure_start));
            key.ret_ty = try importType(self, slot, key.ret_ty) orelse return false;
            for (&key.arg_tys) |*ty| ty.* = try importType(self, slot, ty.*) orelse return false;
        },
    };
    try self.out.closures.ensureUnusedCapacity(self.gpa, slot.closures.len);
    for (slot.closures, 0..) |record, i| {
        var copy = record;
        copy.closure_ty = slot.closure_ids[i];
        copy.use_aliases = try record.use_aliases.clone(self.gpa);
        errdefer copy.use_aliases.deinit(self.gpa);
        copy.captures = try record.captures.clone(self.gpa);
        errdefer copy.captures.deinit(self.gpa);
        copy.local_glob_enums = try record.local_glob_enums.clone(self.gpa);
        self.out.closures.appendAssumeCapacity(copy);
    }
    if (slot.static_end) |end| {
        self.out.static_end = end + shift;
        var statics = slot.statics.iterator();
        while (statics.next()) |entry| {
            if (self.out.static_offsets.contains(entry.key_ptr.*)) continue;
            try self.out.static_offsets.put(self.gpa, entry.key_ptr.*, .{ .offset = entry.value_ptr.offset + shift });
        }
    }
    const module = &self.out.module;
    const start = module.functions.items.len;
    for (slot.keys, slot.ids, slot.functions, slot.specs) |discovery, *id, *func, signature| id.* = switch (discovery) {
        .getter => |item| blk: {
            const new = try addGetter(self, func, item, "static", shift);
            try self.out.static_getter_fns.put(self.gpa, item, new);
            break :blk new;
        },
        .generated => try addHelper(self, func),
        .table => |table| blk: {
            const new = try addGetter(self, func, table.item, "const", shift);
            try self.out.const_rodata_cache.put(self.gpa, table.item, .{ .slice_getter = .{ .ty = table.ty, .count = table.count, .fn_id = new } });
            break :blk new;
        },
        .known => |id_in_prefix| id_in_prefix,
        .structural => |key| self.out.structural_fns.get(key) orelse blk: {
            const new = try addHelper(self, func);
            try self.out.structural_fns.put(self.gpa, key, new);
            break :blk new;
        },
        .helper => |h| self.out.helpers.get(h) orelse blk: {
            const new = try addHelper(self, func);
            self.out.helpers.set(h, new);
            break :blk new;
        },
        .cached => |h| blk: {
            const cache = h.field(self.out);
            if (cache.* == null) cache.* = try addHelper(self, func);
            break :blk cache.*.?;
        },
        .item => |key| if (signature) |spec| try registerResolved(self, key, spec) else self.out.mono_map.get(key) orelse try lower_traits.ensureMonoFnWithConsts(self.gpa, self.ws, self.res, self.tc, self.out, key.item_id, key.self_ty, key.type_args, key.const_args),
        .closure => |key| try lower.ensureClosureFn(self.gpa, self.ws, self.res, self.tc, self.out, key.closure_id, &key.arg_tys, key.ret_ty, key.abi),
    };
    const base = try module.addAlignedRodata(self.gpa, slot.data, slot.alignment);
    for (slot.constants) |*entry| {
        const cached = try self.out.const_rodata_cache.getOrPut(self.gpa, entry.item);
        if (!cached.found_existing) {
            cached.value_ptr.* = entry.value;
            cached.value_ptr.rodata.off += base;
        }
        entry.target = cached.value_ptr.rodata.off;
    }
    for (slot.tables) |*ref| {
        const entry = try self.out.vtable_cache.getOrPut(self.gpa, ref.key);
        if (!entry.found_existing) entry.value_ptr.* = base + ref.offset;
        ref.target = entry.value_ptr.*;
    }
    // Lazy slots are materialized exactly once, regardless of whether
    // the call or the coercion appeared first in the FIFO.
    for (slot.lazy) |vt| {
        for (slot.tables) |ref| {
            if (ref.offset != vt.rodata_start or ref.target != base + ref.offset) continue;
            var copy = vt;
            copy.concrete_ty = ref.key.concrete_ty;
            copy.rodata_start = ref.target;
            copy.items_start = @intCast(self.out.lazy_vtable_items.items.len);
            const items = slot.methods[vt.items_start..][0..vt.items_len];
            try self.out.lazy_vtable_items.appendSlice(self.gpa, items);
            try self.out.lazy_vtables.append(self.gpa, copy);
            for (items, 0..) |item, i| {
                const index: u32 = @intCast(i);
                if (!self.out.live_vtable_slots.contains(.{ .trait_item = vt.trait_item, .slot = index })) continue;
                const callee = try ensureMonoFn(self.gpa, self.ws, self.res, self.tc, self.out, item, copy.concrete_ty, @splat(typeck.TY_ERROR));
                try module.vtable_entries.append(self.gpa, .{ .rodata_offset = copy.rodata_start + index * 4, .callee = callee });
            }
        }
    }
    entries: for (slot.entries) |entry| {
        for (slot.lazy) |vt| if (entry.rodata_offset -% vt.rodata_start < vt.items_len * 4) continue :entries;
        try module.vtable_entries.append(self.gpa, .{ .rodata_offset = base + entry.rodata_offset, .callee = if (entry.callee & published != 0) entry.callee & ~published else slot.ids[entry.callee] });
    }
    var live = slot.live_slots.keyIterator();
    while (live.next()) |key| {
        if ((try self.out.live_vtable_slots.getOrPut(self.gpa, key.*)).found_existing) continue;
        for (self.out.lazy_vtables.items) |vt| {
            if (vt.trait_item != key.trait_item or key.slot >= vt.items_len) continue;
            const item = self.out.lazy_vtable_items.items[vt.items_start + key.slot];
            const callee = try ensureMonoFn(self.gpa, self.ws, self.res, self.tc, self.out, item, vt.concrete_ty, @splat(typeck.TY_ERROR));
            try module.vtable_entries.append(self.gpa, .{ .rodata_offset = vt.rodata_start + key.slot * 4, .callee = callee });
        }
    }
    for (slot.externs, slot.symbols) |name, *id| id.* = try module.internExternSym(self.gpa, name);
    for (module.functions.items[start..]) |*func| if (func.insts.len > 0) {
        relocate(slot, func, base, false);
    };
    relocate(slot, &slot.result.?, base, true);
    module.functions.items[slot.id] = slot.result.?;
    slot.result = null;
    return true;
}

// Getter arena addresses are gep(atomic_load(global_addr(24)), offset).
// Only the direct index is an arena relocation. Field/guard offsets are
// relative to that pointer and constants have dedicated instruction slots.
fn rebaseGetter(func: *ssa.Function, shift: u32) void {
    if (shift == 0) return;
    const insts = func.insts.slice();
    const ops = insts.items(.op);
    const lhs = insts.items(.lhs);
    for (ops, lhs, insts.items(.rhs)) |op, base, index| {
        if (op != .gep or ops[base] != .atomic_load) continue;
        const global = lhs[base];
        if (ops[global] != .global_addr or lhs[global] != 24) continue;
        std.debug.assert(ops[index] == .const_u64);
        lhs[index] += shift;
    }
}

// Runtime helpers have literal names. Getter names come from a growing
// worker interner, so rebuild them from their durable identity.
fn addGetter(self: *Wave, func: *const ssa.Function, item: ItemId, comptime kind: []const u8, shift: u32) !FnId {
    try self.out.getter_names.ensureUnusedCapacity(self.gpa, 1);
    const name = try std.fmt.allocPrint(self.gpa, "__blaze_" ++ kind ++ "_{d}", .{item});
    self.out.getter_names.appendAssumeCapacity(name);
    const id = try addHelper(self, func);
    const copy = &self.out.module.functions.items[id];
    copy.name = name;
    rebaseGetter(copy, shift);
    return id;
}

fn addHelper(self: *Wave, func: *const ssa.Function) !FnId {
    try self.out.module.functions.ensureUnusedCapacity(self.gpa, 1);
    const copy = try @import("../../../../ir/verify_packet.zig").cloneFunction(self.gpa, func);
    return appendRuntimeHelper(self.gpa, self.out, copy, func.param_count, func.ret_type);
}
fn relocate(slot: *Slot, func: *ssa.Function, base: u32, comptime body: bool) void {
    const insts = func.insts.slice();
    for (0..if (body) slot.fixups.len else func.insts.len) |index| {
        const i = if (body) slot.fixups[index] else index;
        const aux = &insts.items(.aux)[i];
        const lhs = &insts.items(.lhs)[i];
        switch (insts.items(.op)[i]) {
            .call, .fn_ptr => aux.* = if (aux.* & published != 0) aux.* & ~published else slot.ids[aux.*],
            .str_ptr => lhs.* = if (lhs.* & published != 0) lhs.* & ~published else for (slot.tables) |ref| {
                if (lhs.* == ref.offset) break ref.target;
            } else for (slot.constants) |entry| {
                if (lhs.* == entry.value.rodata.off) break entry.target;
            } else lhs.* + base,
            .extern_addr => lhs.* = slot.symbols[lhs.*],
            else => {},
        }
    }
}
