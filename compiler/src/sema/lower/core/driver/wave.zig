const lower = @import("../../../lower.zig");
const std = lower.std;
const Allocator = lower.Allocator;
const parser = lower.parser;
const ssa = lower.ssa;
const workspace = lower.workspace;
const resolve = lower.resolve;
const typeck = lower.typeck;
const ItemId = lower.ItemId;
const FnId = lower.FnId;
const LowerOptions = lower.LowerOptions;
const MonoFnSpec = lower.MonoFnSpec;
const LoweredModule = lower.LoweredModule;
const lowerFunctionBody = lower.lowerFunctionBody;
const lowerClosureBody = lower.lowerClosureBody;
const BuilderArena = @import("functions.zig").BuilderArena;
const FnScratch = @import("functions.zig").FnScratch;
const FnLists = @import("functions.zig").FnLists;
const finishBuilderFromArena = @import("functions.zig").finishBuilderFromArena;

const pool = @import("../../../../fast/work_pool.zig");
pub const Worker = struct {
    structs: typeck.TypeContext.LowerStructs,
    slab: BuilderArena,
    memory: std.heap.ArenaAllocator,
    // A discarded snapshot still backs earlier slots until the join.
    snapshot: enum { fresh, ready, discarded },
    // None of these lists escape a body. Keep capacity for the next body
    // instead of leaving a separate copy of every callee spec in the arena.
    lists: FnLists,
    specs: @FieldType(LoweredModule, "fn_specs"),
    abis: @FieldType(LoweredModule, "fn_abis"),
    mono: @FieldType(LoweredModule, "mono_map"),
    fast: @FieldType(LoweredModule, "fast_mono_cache"),
    closures: @FieldType(LoweredModule, "closures"),
    ws: *workspace.Workspace,
    tc: *typeck.TypeContext,
};

const CachedHelper = enum {
    reserve,
    push,
    extend,
    bytes_eq,
    validate_utf8,

    pub fn field(self: CachedHelper, out: *LoweredModule) *?FnId {
        return switch (self) {
            .reserve => &out.vec_reserve_fn,
            .push => &out.vec_push_fn,
            .extend => &out.vec_extend_fn,
            .bytes_eq => &out.bytes_eq_fn,
            .validate_utf8 => &out.validate_utf8_fn,
        };
    }
};
const Table = struct { item: ItemId, ty: lower.TypeId, count: ?u32 };
const Discovery = union(enum) { generated, getter: ItemId, table: Table, known: FnId, item: lower.MonoKey, closure: lower.ClosureCallKey, structural: LoweredModule.StructuralKey, helper: lower.Helper, cached: CachedHelper };
const TableRef = struct { key: lower.VtableKey, offset: u32, target: u32 = 0 };
const StaticData = struct {
    item: ItemId,
    value: @import("../../demand_lower.zig").ConstRodataVal,
    target: u32 = 0,
};
pub const Slot = struct {
    id: FnId,
    result: ?ssa.Function = null,
    statics: @FieldType(LoweredModule, "static_offsets") = .empty,
    constants: []StaticData = &.{},
    fixups: []const u32 = &.{},
    entries: []const ssa.VtableEntry = &.{},
    lazy: []LoweredModule.LazyVtable = &.{},
    methods: []const ItemId = &.{},
    tables: []TableRef = &.{},
    live_slots: @FieldType(LoweredModule, "live_vtable_slots") = .empty,
    static_end: ?u32 = null,
    failure: ?anyerror = null,
    functions: []const ssa.Function = &.{},
    source: *const typeck.TypeContext = undefined,
    closure_ids: []lower.TypeId = &.{},
    closure_start: usize = 0,
    closures: []lower.ClosureRecord = &.{},
    symbols_from: *const workspace.Workspace = undefined,
    specs: []?*const MonoFnSpec = &.{},
    keys: []Discovery = &.{},
    ids: []FnId = &.{},
    data: []const u8 = &.{},
    alignment: u32 = 1,
    externs: []const []u8 = &.{},
    symbols: []u32 = &.{},
};

// Helper IDs from the immutable prefix bypass the local callee table.
const published = LoweredModule.published;
fn inherited(id: ?FnId) ?FnId {
    return if (id) |i| i | published else null;
}

pub const BodyJob = struct {
    index: u32,
    weight: u32,

    pub fn heavier(_: void, a: BodyJob, b: BodyJob) bool {
        return if (a.weight == b.weight) a.index < b.index else a.weight > b.weight;
    }

    // Parser nodes are postorder. The distance from the last signature
    // node to the block approximates body size without walking the tree.
    pub fn estimate(ws: *const workspace.Workspace, res: *const resolve.ResolveResult, spec: *const MonoFnSpec) u32 {
        if (spec.kind != .fn_item or spec.item_id >= res.items.len) return 0;
        const ast = &ws.files.items(.ast)[spec.file_id];
        const info = ast.fnInfo(res.items.items(.ast_node)[spec.item_id]);
        if (info.body == parser.null_node) return 0;
        if (info.ret_ty != parser.null_node) return info.body -| info.ret_ty;
        if (info.params.len != 0) return info.body -| info.params[info.params.len - 1];
        return ast.nodes.items(.rhs)[info.body] -| ast.nodes.items(.lhs)[info.body];
    }
};

pub const Wave = struct {
    jobs: []const BodyJob,
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tc: *typeck.TypeContext,
    out: *LoweredModule,
    opts: LowerOptions,
    workers: []Worker,
    slots: []Slot,
    start: usize,
    static_start: u32,
    type_count: usize,

    pub fn sharedKey(self: *const Wave, key: lower.MonoKey) bool {
        if (key.self_ty >= self.type_count) return false;
        for (key.type_args) |ty| if (ty >= self.type_count) return false;
        return true;
    }

    pub fn run(self: *Wave, rank: usize, ctx: *pool.WorkerCtx) void {
        const i = self.jobs[rank].index;
        const slot = &self.slots[i];
        slot.* = .{ .id = self.out.work_queue.items[self.start + i] };
        const w = &self.workers[ctx.worker_id];
        defer w.slab.reset();
        // Errors and discoveries requiring global state are resolved by the
        // owner at this exact FIFO position, including diagnostic reporting.
        self.lowerBody(w, slot, .shared) catch |err| {
            if (err == error.RequiresOwner) {
                // Repeat against an independent module for first-use statics
                // and inherited closure bounds. Never write the frozen prefix.
                w.slab.reset();
                self.lowerBody(w, slot, .isolated) catch |second| {
                    if (w.snapshot == .ready) w.snapshot = .discarded;
                    if (second == error.OutOfMemory) slot.failure = second;
                };
                return;
            }
            if (err == error.OutOfMemory) slot.failure = err;
            // A failed resolver can leave an incomplete local nominal type.
            // Keep earlier slots alive but start a fresh snapshot for the next body.
            if (w.snapshot == .ready) w.snapshot = .discarded;
        };
    }

    fn lowerBody(self: *Wave, w: *Worker, slot: *Slot, mode: enum { shared, isolated }) !void {
        const a = w.memory.allocator();
        if (w.snapshot != .ready) {
            if (w.snapshot == .fresh) _ = w.memory.reset(.retain_capacity);
            w.ws = try a.create(workspace.Workspace);
            w.tc = try a.create(typeck.TypeContext);
            w.ws.* = self.ws.*;
            w.ws.interner = self.ws.interner.overlay();
            w.tc.* = try self.tc.lowerSnapshot(a, if (w.snapshot == .fresh) &w.structs else null);
            w.closures = self.out.closures;
            w.lists = .{};
            w.specs = .empty;
            w.abis = .empty;
            w.mono = .empty;
            w.fast = .empty;
            w.snapshot = .ready;
        }
        const parent = self.out;
        var local = LoweredModule{
            .wave_parent = if (mode == .isolated) null else parent,
            .static_end = self.static_start,
            // The Unicode tables are immutable. Mark their global offsets
            // just like inherited constants so relocation skips the local base.
            .char_tables = if (parent.char_tables) |tables| .{
                .pages = tables.pages | published,
                .data = tables.data | published,
            } else null,
            .fn_specs = w.specs,
            .fn_abis = w.abis,
            .mono_map = w.mono,
            .fast_mono_cache = w.fast,
            .array_methods_start = parent.array_methods_start,
            .into_iter_items = parent.into_iter_items,
            .closures = w.closures,
            .args_iter_ty = parent.args_iter_ty,
            .args_os_iter_ty = parent.args_os_iter_ty,
            .byte_matches_ty = parent.byte_matches_ty,
        };
        slot.closure_start = w.closures.items.len;
        if (mode == .isolated) {
            local.closures = try w.closures.clone(a);
            local.static_offsets = try parent.static_offsets.clone(a);
            local.static_getter_fns = try parent.static_getter_fns.clone(a);
            var getters = local.static_getter_fns.valueIterator();
            while (getters.next()) |id| id.* |= published;
            local.const_rodata_cache = try parent.const_rodata_cache.clone(a);
            var constants = local.const_rodata_cache.valueIterator();
            while (constants.next()) |data| switch (data.*) {
                .none => {},
                .rodata => |*r| r.off |= published,
                .slice_getter => |*g| g.fn_id |= published,
            };
        }
        defer if (mode == .shared) {
            w.closures = local.closures;
        };
        for (std.enums.values(lower.Helper)) |h| local.helpers.set(h, inherited(parent.helpers.get(h)));
        inline for (std.enums.values(CachedHelper)) |h| h.field(&local).* = inherited(h.field(parent).*);
        var scratch = FnScratch{ .arena = &w.slab, .lists = w.lists };
        defer {
            w.lists = scratch.lists;
            w.specs = local.fn_specs;
            w.abis = local.fn_abis;
            w.mono = local.mono_map;
            w.fast = local.fast_mono_cache;
            w.specs.clearRetainingCapacity();
            w.abis.clearRetainingCapacity();
            w.mono.clearRetainingCapacity();
            w.fast.clearRetainingCapacity();
        }
        const spec = parent.fn_specs.items[slot.id];
        const abi = parent.fn_abis.items[slot.id];
        switch (spec.kind) {
            .fn_item => try lowerFunctionBody(a, w.ws, self.res, w.tc, &local, spec, abi, self.opts, &scratch),
            .closure => try lowerClosureBody(a, w.ws, self.res, w.tc, &local, spec, abi, self.opts, &scratch),
            .runtime_helper => return,
        }
        if (mode == .isolated) {
            for (parent.closures.items, local.closures.items[0..parent.closures.items.len]) |*old, *new| {
                if (old.bound_output != new.bound_output or !std.mem.eql(lower.TypeId, &old.bound_inputs, &new.bound_inputs)) return;
            }
            // Retain only newly promoted statics. Ordinary constants can
            // live at distinct addresses, even across different workers.
            var data: std.ArrayList(StaticData) = .empty;
            var constants = local.const_rodata_cache.iterator();
            while (constants.next()) |entry| switch (entry.value_ptr.*) {
                .none, .slice_getter => {},
                .rodata => |r| if (r.mode == .static and r.off & published == 0) {
                    try data.append(a, .{ .item = entry.key_ptr.*, .value = entry.value_ptr.* });
                },
            };
            slot.constants = data.items;
            var statics = local.static_offsets.iterator();
            while (statics.next()) |entry| {
                if (entry.value_ptr.offset < self.static_start) continue;
                if (entry.value_ptr.initializer != null or !local.static_getter_fns.contains(entry.key_ptr.*)) return;
                try slot.statics.put(a, entry.key_ptr.*, entry.value_ptr.*);
            }
        }
        if (local.module.rodata.items.len >= published or w.tc.types.len >= published or (local.char_tables != null and parent.char_tables == null)) return;
        slot.entries = local.module.vtable_entries.items;
        slot.lazy = local.lazy_vtables.items;
        slot.methods = local.lazy_vtable_items.items;
        slot.tables = try a.alloc(TableRef, local.vtable_cache.count());
        var vtables = local.vtable_cache.iterator();
        for (slot.tables) |*ref| {
            const entry = vtables.next().?;
            ref.* = .{ .key = entry.key_ptr.*, .offset = entry.value_ptr.* };
        }
        std.mem.sort(TableRef, slot.tables, {}, struct {
            fn before(_: void, left: TableRef, right: TableRef) bool {
                return left.offset < right.offset;
            }
        }.before);
        // A constant table getter embeds absolute offsets in the static arena.
        // Reserve against the frozen watermark and validate it at commit.
        if (local.static_end != self.static_start) {
            slot.static_end = local.static_end;
        }
        slot.functions = local.module.functions.items;
        if (local.args_iter_ty != parent.args_iter_ty or local.args_os_iter_ty != parent.args_os_iter_ty or local.byte_matches_ty != parent.byte_matches_ty) return;
        // The body uses a slot index, independent of the final table layout.
        // Replay first uses against all tables visible at this FIFO position.
        slot.live_slots = local.live_vtable_slots;
        // The next job can grow the closure list before the owner joins.
        // Capture arrays remain in this wave's arena, independent of the list.
        slot.closures = try a.dupe(lower.ClosureRecord, local.closures.items[slot.closure_start..]);
        slot.closure_ids = try a.alloc(lower.TypeId, slot.closures.len);
        @memset(slot.closure_ids, typeck.TY_ERROR);
        slot.symbols_from = w.ws;
        slot.source = w.tc;
        slot.keys = try a.alloc(Discovery, local.fn_specs.items.len);
        @memset(slot.keys, .generated);
        slot.ids = try a.alloc(FnId, slot.keys.len);
        slot.specs = try a.alloc(?*const MonoFnSpec, slot.keys.len);
        @memset(slot.specs, null);
        var it = local.mono_map.iterator();
        while (it.next()) |entry| {
            const key = entry.key_ptr.*;
            // IDs beyond the frozen prefix are worker-local, even if the
            // same numeric ID is assigned by an earlier publication.
            const known = if (self.sharedKey(key)) parent.mono_map.get(key) else null;
            const signature = &local.fn_specs.items[entry.value_ptr.*];
            if (known == null and self.sharedSignature(signature, w.ws.interner.first_local)) {
                const copy = try a.create(MonoFnSpec);
                signature.copyTo(copy);
                slot.specs[entry.value_ptr.*] = copy;
            }
            slot.keys[entry.value_ptr.*] = if (known) |id| .{ .known = id } else .{ .item = key };
        }
        var closures = local.closure_fn_map.iterator();
        while (closures.next()) |entry| slot.keys[entry.value_ptr.*] = .{ .closure = entry.key_ptr.* };
        var structural = local.structural_fns.iterator();
        while (structural.next()) |entry| slot.keys[entry.value_ptr.*] = .{ .structural = entry.key_ptr.* };
        for (std.enums.values(lower.Helper)) |h| {
            if (local.helpers.get(h)) |id| {
                if (id & published == 0) slot.keys[id] = .{ .helper = h };
            }
        }
        inline for (std.enums.values(CachedHelper)) |h| {
            if (h.field(&local).*) |id| {
                if (id & published == 0) slot.keys[id] = .{ .cached = h };
            }
        }
        if (slot.static_end != null) {
            var getters = local.static_getter_fns.iterator();
            while (getters.next()) |entry| if (entry.value_ptr.* & published == 0) {
                slot.keys[entry.value_ptr.*] = .{ .getter = entry.key_ptr.* };
            };
            var tables = local.const_rodata_cache.iterator();
            while (tables.next()) |entry| switch (entry.value_ptr.*) {
                .slice_getter => |getter| if (getter.fn_id & published == 0) {
                    slot.keys[getter.fn_id] = .{ .table = .{ .item = entry.key_ptr.*, .ty = getter.ty, .count = getter.count } };
                },
                .none, .rodata => {},
            };
        }
        for (slot.keys, local.fn_specs.items) |key, spec_row| {
            if (key == .generated and spec_row.kind != .runtime_helper) return;
            if (spec_row.kind == .closure and spec_row.param_len > 4 + @as(usize, @intFromBool(spec_row.closure_abi != .function_pointer))) return;
        }
        slot.data = local.module.rodata.items;
        slot.alignment = @max(local.module.rodata_alignment, if (slot.entries.len + slot.lazy.len > 0) @as(u32, 4) else 1);
        slot.externs = local.module.extern_syms.items;
        slot.symbols = try a.alloc(u32, slot.externs.len);
        // Scan the large bodies while their instructions are still hot.
        // The owner only visits instructions that carry a relocatable ID.
        var result = try finishBuilderFromArena(&scratch.builder, self.gpa);
        errdefer result.deinit(self.gpa);
        var fixups: std.ArrayList(u32) = .empty;
        for (result.insts.items(.op), 0..) |op, i| switch (op) {
            .call, .fn_ptr => {
                const id = &result.insts.items(.aux)[i];
                if (id.* & published != 0) {
                    id.* &= ~published;
                } else if (slot.keys[id.*] == .known) {
                    id.* = slot.keys[id.*].known;
                } else try fixups.append(a, @intCast(i));
            },
            .str_ptr, .extern_addr => try fixups.append(a, @intCast(i)),
            else => {},
        };
        slot.fixups = fixups.items;
        slot.result = result;
    }

    // A signature may cross the join only if all IDs belong to the frozen
    // prefix and no scope borrows worker memory.
    fn sharedSignature(self: *Wave, spec: *const MonoFnSpec, first_local: u32) bool {
        const subst = &spec.subst;
        if (spec.self_ty >= self.type_count or spec.ret_ty >= self.type_count or
            subst.aliases != null or subst.self_ty >= self.type_count or subst.self_owner_sym.index() >= first_local) return false;
        for (subst.args[0..subst.len], subst.params[0..subst.len]) |ty, name| {
            if (ty >= self.type_count or name.index() >= first_local) return false;
        }
        for (subst.const_params[0..subst.const_len]) |name| if (name.index() >= first_local) return false;
        for (spec.params[0..spec.param_len]) |param| {
            if (param.ty >= self.type_count or param.name.index() >= first_local) return false;
        }
        return true;
    }
};
