const lower = @import("../../lower.zig");
const lower_traits = @import("../traits.zig");
const ensureMonoFn = lower.ensureMonoFn;
const appendRuntimeHelper = lower.appendRuntimeHelper;
const std = lower.std;
const Allocator = lower.Allocator;
const parser = lower.parser;
const ssa = lower.ssa;
const workspace = lower.workspace;
const resolve = lower.resolve;
const typeck = lower.typeck;
const SymId = lower.SymId;
const ItemId = lower.ItemId;
const ValueId = lower.ValueId;
const FnId = lower.FnId;
const IrType = lower.IrType;
const NONE = lower.NONE;
const Diagnostic = lower.Diagnostic;
const LowerOptions = lower.LowerOptions;
const MonoFnSpec = lower.MonoFnSpec;
const max_ssa_params = lower.max_ssa_params;
const FnAbi = lower.FnAbi;
const LoweredModule = lower.LoweredModule;
const isPairType = lower.isPairType;
const isPtrType = lower.isPtrType;
const TestPath = lower.TestPath;
const FnLowerer = lower.FnLowerer;
const lowerFunctionBody = lower.lowerFunctionBody;
const lowerClosureBody = lower.lowerClosureBody;

/// Demand-driven lowering from root (`main()` or root-crate non-generic fns when library/SFI).
pub fn lowerWorkspace(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    opts: LowerOptions,
) !LoweredModule {
    return lowerWithRoots(gpa, ws, res, tctx, opts, null, null);
}

pub const Profile = struct {
    io: std.Io,
    waves: usize = 0,
    serial_count: usize = 0,
    retries: usize = 0,
    serial_ns: i96 = 0,
    parallel_ns: i96 = 0,
    publish_ns: i96 = 0,
    retry_ns: i96 = 0,

    fn now(self: *Profile) i96 {
        return std.Io.Clock.now(.boot, self.io).nanoseconds;
    }
};

pub fn lowerWithRoots(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tctx: *typeck.TypeContext, opts: LowerOptions, exports: ?*std.ArrayList(FnId), profile: ?*Profile) !LoweredModule {
    var reported = false;
    var effective = opts;
    if (opts.json_errors or opts.collect_errors > 1) effective.print_error = false;
    return lowerWorkspaceImpl(gpa, ws, res, tctx, effective, &reported, exports, profile) catch |err| {
        if (opts.json_errors and !reported)
            std.debug.print("{f}\n", .{std.json.fmt(Diagnostic{ .kind = @errorName(err) }, .{})});
        return err;
    };
}

// Block declarations already have nominal IDs. Index their inherent methods
// before workers start, keeping the resolver's shared tables immutable.
fn registerBlockMethods(gpa: Allocator, scratch: Allocator, ws: *workspace.Workspace, res: *resolve.ResolveResult) !void {
    if (res.block_types.count() == 0) return;
    var visited: std.AutoHashMapUnmanaged(resolve.BlockNode, void) = .empty;
    var cloned = false;
    var blocks = res.block_types.keyIterator();
    while (blocks.next()) |key| {
        const block = key.block.node;
        const fi = key.block.file;
        if ((try visited.getOrPut(scratch, key.block)).found_existing) continue;
        const ast = &ws.files.items(.ast)[fi];
        const tags = ast.nodes.items(.tag);
        const lhs = ast.nodes.items(.lhs);
        const rhs = ast.nodes.items(.rhs);
        const lexed = &ws.files.items(.lexed)[fi];
        const src = ws.files.items(.src)[fi];
        for (ast.extra_data.items[lhs[block]..rhs[block]]) |stmt| {
            if (tags[stmt] != .stmt_item) continue;
            const node = lhs[stmt];
            if (node == parser.null_node or tags[node] != .item_impl or ast.cfg_disabled_nodes.contains(node) or (!ws.include_tests and ast.cfg_test_nodes.contains(node))) continue;
            const info = ast.implInfo(node);
            if (info.is_negative or info.trait_ty != parser.null_node or info.self_ty == parser.null_node or tags[info.self_ty] != .ty_path) continue;
            const start = lhs[info.self_ty];
            if (rhs[info.self_ty] != start + 1) continue;
            const symbol = ws.interner.lookup(resolve.tokText(src, lexed, start)) orelse continue;
            const owner = res.blockType(fi, block, symbol) orelse continue;
            for (info.members) |member| {
                if (tags[member] != .item_fn or ast.cfg_disabled_nodes.contains(member) or (!ws.include_tests and ast.cfg_test_nodes.contains(member))) continue;
                if (!cloned) {
                    res.items = try res.items.clone(scratch);
                    res.declaring_block = try res.declaring_block.clone(scratch);
                    res.inherent_methods = try res.inherent_methods.clone(scratch);
                    cloned = true;
                }
                const name = try ws.interner.intern(gpa, resolve.tokText(src, lexed, ast.fnInfo(member).name_tok));
                const method: ItemId = @intCast(res.items.len);
                const entry = try res.inherent_methods.getOrPut(scratch, .{ .owner = owner, .name = name });
                if (entry.found_existing) return error.AmbiguousMethod;
                entry.value_ptr.* = method;
                try res.declaring_block.put(scratch, method, block);
                try res.items.append(scratch, .{ .kind = .method_def, .name = name, .scope = res.items.items(.scope)[owner], .owner_type = symbol, .trait_name = .empty, .file_id = fi, .ast_node = member, .impl_node = node, .resolved = true });
            }
        }
    }
}

fn lowerWorkspaceImpl(
    gpa: Allocator,
    ws: *workspace.Workspace,
    original: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    opts: LowerOptions,
    reported: *bool,
    exports: ?*std.ArrayList(FnId),
    profile: ?*Profile,
) !LoweredModule {
    const arena = try gpa.create(BuilderArena);
    defer gpa.destroy(arena);
    arena.init(gpa);
    defer arena.deinit();
    var scratch = FnScratch{ .arena = arena };
    defer scratch.deinit(gpa);
    var out: LoweredModule = .{};
    errdefer out.deinit(gpa);
    errdefer reported.* = out.reported_single;

    var local = original.*;
    var storage = std.heap.ArenaAllocator.init(gpa);
    defer storage.deinit();
    try registerBlockMethods(gpa, storage.allocator(), ws, &local);
    out.array_methods_start = local.items.len;
    try lower_traits.registerArrays(gpa, ws, &local);
    defer if (local.items.len != out.array_methods_start) local.items.deinit(gpa);
    const res = &local;
    const kinds = res.items.items(.kind);
    const names = res.items.items(.name);
    const file_ids = res.items.items(.file_id);
    const ast_nodes = res.items.items(.ast_node);
    // Preserve distinct impls for T, &T and &mut T under the same nominal owner.
    if (ws.interner.lookup("into_iter")) |method| {
        for (names, 0..) |name, i| {
            if (name == method and kinds[i] == .method_def)
                try out.into_iter_items.put(gpa, .{ .file = file_ids[i], .node = ast_nodes[i] }, @intCast(i));
        }
    }

    // 1. Discover `main` in root crate (crate 0), preferring crate 0 root file.
    var main_item: ?ItemId = null;
    const main_name = ws.interner.lookup("main");
    for (res.topo_order.items) |item_id| {
        if (names[item_id] != main_name or kinds[item_id] != .fn_def) continue;
        const fi = file_ids[item_id];
        const ast = &ws.files.items(.ast)[fi];
        if (ast.fnInfo(ast_nodes[item_id]).body == parser.null_node) continue;
        const is_root = ws.crates.len > 0 and ws.crates.items(.root_file)[0] == fi;
        if (main_item == null or is_root) main_item = item_id;
    }

    if (opts.test_mode) {
        for (res.test_items.items) |entry| {
            if (entry.ignored) continue;
            // Directory members have workspace-relative roots. Cargo loads external
            // dependency roots by absolute path. Their functions remain reachable
            // through calls, but their private tests belong to separate invocations.
            const owner = ws.files.items(.crate_id)[file_ids[entry.item_id]];
            const root_file = ws.crates.items(.root_file)[owner];
            if (owner != 0 and root_file != NONE and std.fs.path.isAbsolute(ws.interner.get(ws.files.items(.path)[root_file]))) continue;
            if (opts.test_filter) |filter| {
                if (std.mem.endsWith(u8, filter, "$")) {
                    if (!std.mem.endsWith(u8, entry.qualified_name, filter[0 .. filter.len - 1])) continue;
                } else if (std.mem.indexOf(u8, entry.qualified_name, filter) == null) continue;
            }
            const id = try ensureMonoFn(gpa, ws, res, tctx, &out, entry.item_id, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
            try out.test_fns.append(gpa, .{ .fn_id = id, .name = entry.qualified_name, .should_panic = entry.should_panic, .ignored = false });
        }
        if (out.test_fns.items.len == 0) return out;
    } else if (main_item) |mi| {
        const main_fn_id = try ensureMonoFn(gpa, ws, res, tctx, &out, mi, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
        out.main_fn = main_fn_id;
    } else {
        // Library / SFI snippet without `main`: enqueue non-generic top-level functions in crate 0.
        for (res.topo_order.items) |item_id| {
            if (kinds[item_id] != .fn_def) continue;
            const fi = file_ids[item_id];
            if (ws.files.items(.crate_id)[fi] != 0) continue;
            const node = ast_nodes[item_id];
            if (ws.files.items(.ast)[fi].fnInfo(node).body == parser.null_node) continue;
            const gparams = try typeck.extractFnGenericParams(gpa, ws, fi, node);
            if (gparams.len > 0) continue;
            if (tctx.fn_sigs.get(item_id)) |sig| {
                if (sig.inputs.len != 0) continue;
            }
            _ = try ensureMonoFn(gpa, ws, res, tctx, &out, item_id, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
        }
    }

    if (!opts.test_mode) for (res.topo_order.items) |item| {
        if (kinds[item] != .fn_def) continue;
        const fi = file_ids[item];
        if (ws.files.items(.crate_id)[fi] != 0) continue;
        const ast = &ws.files.items(.ast)[fi];
        if (ast.summary.extern_count == 0) continue;
        const node = ast_nodes[item];
        const tags = ws.files.items(.lexed)[fi].tokens.items(.tag);
        // Immediately preceding modifiers only. Never search through attributes.
        var pos = ast.nodes.items(.main_tok)[node];
        if (pos > 0 and (tags[pos - 1] == .str_lit or tags[pos - 1] == .raw_str_lit)) pos -= 1;
        if (pos == 0 or tags[pos - 1] != .kw_extern) continue;
        pos -= 1;
        if (pos > 0 and tags[pos - 1] == .kw_unsafe) pos -= 1;
        if (pos > 0 and tags[pos - 1] == .kw_async) pos -= 1;
        if (pos > 0 and tags[pos - 1] == .kw_const) pos -= 1;
        if (pos == 0 or tags[pos - 1] != .kw_pub or ast.fnInfo(node).body == parser.null_node) continue;
        if ((try typeck.extractFnGenericParams(gpa, ws, fi, node)).len != 0) continue;
        const id = try ensureMonoFn(gpa, ws, res, tctx, &out, item, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
        if (exports) |roots| try roots.append(gpa, id);
    };

    if (out.work_queue.items.len == 0) return error.NoFunctionsToLower;

    // 2. Drain demand-driven work queue (FIFO) until transitive closure of reachable items is lowered!
    if (kinds.len >= 1024) {
        const capacity: u32 = @intCast(@min(kinds.len / 4, 8192));
        try out.module.functions.ensureTotalCapacity(gpa, capacity);
        try out.fn_abis.ensureTotalCapacity(gpa, capacity);
        try out.mono_map.ensureTotalCapacity(gpa, capacity);
        try out.work_queue.ensureTotalCapacity(gpa, capacity);
        try out.fn_specs.ensureTotalCapacity(gpa, capacity);
        try out.fn_by_item.ensureTotalCapacity(gpa, capacity);
        try out.fn_by_name.ensureTotalCapacity(gpa, capacity);
    }
    var lease: ?pool.SharedPoolLease = null;
    defer if (lease) |l| l.release();
    // A wave borrows the resolver, workspace, type tables and module prefix
    // until the pool joins. Workers own every append and memoization write.
    // Only the owner assigns durable IDs, walking the original FIFO order.
    var workers: []Worker = &.{};
    defer {
        for (workers) |*w| {
            w.slab.deinit();
            w.structs.rows.deinit(gpa);
            w.memory.deinit();
        }
        gpa.free(workers);
    }
    const parallel = opts.jobs != 1 and opts.collect_errors <= 1 and (gpa.vtable == std.heap.smp_allocator.vtable or
        (@import("builtin").link_libc and gpa.vtable == std.heap.c_allocator.vtable));
    var batch: std.ArrayList(Slot) = .empty;
    defer batch.deinit(gpa);
    var next: usize = 0;
    while (next < out.work_queue.items.len) {
        const pending = out.work_queue.items.len - next;
        if (!parallel or pending < 16 or out.module.rodata.items.len >= published or out.fn_specs.items.len >= published or tctx.types.len >= published) {
            const begin = if (profile) |p| p.now() else 0;
            defer if (profile) |p| {
                p.serial_count += 1;
                p.serial_ns += p.now() - begin;
            };
            try serial(gpa, ws, res, tctx, &out, opts, out.work_queue.items[next], &scratch);
            next += 1;
            continue;
        }
        if (lease == null) {
            lease = try pool.acquirePool(std.Io.Threaded.global_single_threaded.io(), opts.jobs);
            workers = try gpa.alloc(Worker, lease.?.pool.threadCount());
            for (workers) |*w| {
                w.slab.init(gpa);
                w.structs = .{ .allocator = gpa };
                w.memory = std.heap.ArenaAllocator.init(gpa);
            }
        }
        try batch.resize(gpa, pending);
        const slots = batch.items;
        for (workers) |*w| {
            w.used = false;
            w.ready = false;
        }
        var wave = Wave{ .gpa = gpa, .ws = ws, .res = res, .tc = tctx, .out = &out, .opts = opts, .workers = workers, .slots = slots, .start = next, .static_start = out.static_end, .type_count = tctx.types.len };
        wave.opts.print_error = false;
        const begin = if (profile) |p| p.now() else 0;
        lease.?.pool.parallelForLpt(pending, &wave, Wave.run);
        const joined = if (profile) |p| p.now() else 0;
        if (profile) |p| {
            p.parallel_ns += joined - begin;
            p.waves += 1;
        }
        defer if (profile) |p| {
            p.publish_ns += p.now() - joined;
        };
        errdefer for (slots) |*slot| {
            if (slot.result) |*func| func.deinit(gpa);
        };
        for (slots) |*slot| {
            if (slot.failure) |err| return err;
            if (slot.result != null and try wave.publish(slot)) continue;
            if (slot.result) |*func| {
                func.deinit(gpa);
                slot.result = null;
            }
            const retry = if (profile) |p| p.now() else 0;
            defer if (profile) |p| {
                const ns = p.now() - retry;
                p.retry_ns += ns;
                p.publish_ns -= ns;
                p.retries += 1;
            };
            try serial(gpa, ws, res, tctx, &out, opts, slot.id, &scratch);
        }
        next += pending;
    }
    if (out.diagnostics.items.len != 0) return out;

    // Like run mode, the test harness supplies the input path as argv[0].
    const test_path = if (out.test_fns.items.len != 0 and (out.args_iter_ty != null or out.args_os_iter_ty != null)) blk: {
        const root = ws.crates.items(.root_file)[0];
        if (root == NONE) return error.UnsupportedConstruct;
        const path = ws.interner.get(ws.files.items(.path)[root]);
        const offset = try out.module.addRodata(gpa, path);
        _ = try out.module.addRodata(gpa, "\x00");
        break :blk TestPath{ .offset = offset, .len = @intCast(path.len + 1) };
    } else null;
    for (out.test_fns.items) |*test_fn| {
        const abi = out.fn_abis.items[test_fn.fn_id];
        if (!abi.has_sret and test_path == null) continue;
        const wrapper = try emitTestEntry(gpa, tctx, abi, opts, test_path);
        test_fn.fn_id = try appendRuntimeHelper(gpa, &out, wrapper, 0, .void);
    }
    // 3. Optionally emit standalone Mach-O `_blaze_entry` wrapper calling `main()` + Darwin `SYS_exit`.
    if (opts.emit_macho_entry) {
        if (out.main_fn) |main_id| {
            const main_abi = out.fn_abis.items[main_id];
            const entry_fn = try emitMachoEntryWrapper(gpa, tctx, main_id, main_abi);
            out.entry_fn = try out.module.addFunction(gpa, entry_fn);
        }
    } else {
        out.entry_fn = out.main_fn;
    }

    return out;
}

const pool = @import("../../../fast/work_pool.zig");
fn serial(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tc: *typeck.TypeContext, out: *LoweredModule, opts: LowerOptions, id: FnId, scratch: *FnScratch) !void {
    defer scratch.arena.reset();
    if (try buildBody(gpa, ws, res, tc, out, opts, id, scratch)) out.module.functions.items[id] = try finishBuilderFromArena(&scratch.builder, gpa);
}

const Worker = struct {
    structs: typeck.TypeContext.LowerStructs,
    slab: BuilderArena,
    memory: std.heap.ArenaAllocator,
    ready: bool,
    used: bool,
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

const helper_fields = .{ "vec_reserve_fn", "vec_push_fn", "vec_extend_fn", "bytes_eq_fn", "validate_utf8_fn" };
const Table = struct { item: ItemId, ty: lower.TypeId, count: ?u32 };
const Discovery = union(enum) { table: Table, known: FnId, item: lower.MonoKey, closure: lower.ClosureCallKey, structural: LoweredModule.StructuralKey, helper: lower.Helper, cached: usize };
const Slot = struct {
    id: FnId,
    result: ?ssa.Function = null,
    live_slots: @FieldType(LoweredModule, "live_vtable_slots") = .empty,
    static_end: ?u32 = null,
    failure: ?anyerror = null,
    functions: []const ssa.Function = &.{},
    source: *const typeck.TypeContext = undefined,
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

const Wave = struct {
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

    fn run(self: *Wave, i: usize, ctx: *pool.WorkerCtx) void {
        const slot = &self.slots[i];
        slot.* = .{ .id = self.out.work_queue.items[self.start + i] };
        const w = &self.workers[ctx.worker_id];
        defer w.slab.reset();
        // Errors and discoveries requiring global state are resolved by the
        // owner at this exact FIFO position, including diagnostic reporting.
        self.lowerBody(w, slot) catch |err| {
            if (err == error.OutOfMemory) slot.failure = err;
            // A failed resolver can leave an incomplete local nominal type.
            // Keep earlier slots alive but start a fresh snapshot for the next body.
            w.ready = false;
        };
    }

    fn lowerBody(self: *Wave, w: *Worker, slot: *Slot) !void {
        const a = w.memory.allocator();
        if (!w.ready) {
            if (!w.used) _ = w.memory.reset(.retain_capacity);
            w.ws = try a.create(workspace.Workspace);
            w.tc = try a.create(typeck.TypeContext);
            w.ws.* = self.ws.*;
            w.ws.interner = self.ws.interner.overlay();
            w.tc.* = try self.tc.lowerSnapshot(a, if (w.used) null else &w.structs);
            w.used = true;
            w.closures = self.out.closures;
            w.lists = .{};
            w.specs = .empty;
            w.abis = .empty;
            w.mono = .empty;
            w.fast = .empty;
            w.ready = true;
        }
        const parent = self.out;
        var local = LoweredModule{
            .wave_parent = parent,
            .static_end = parent.static_end,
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
        defer w.closures = local.closures;
        for (std.enums.values(lower.Helper)) |h| local.helpers.set(h, inherited(parent.helpers.get(h)));
        inline for (helper_fields) |name| @field(local, name) = inherited(@field(parent, name));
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
        // Vtables and static offsets depend on the global image layout.
        if (local.module.rodata.items.len >= published or w.tc.types.len >= published or local.static_offsets.count() != 0 or local.vtable_cache.count() != 0 or (local.char_tables != null and parent.char_tables == null)) return;
        var registered: usize = local.mono_map.count() + local.closure_fn_map.count() + local.structural_fns.count();
        for (std.enums.values(lower.Helper)) |h| {
            if (local.helpers.get(h)) |id| {
                if (id & published == 0) registered += 1;
            }
        }
        inline for (helper_fields) |field| {
            if (@field(local, field)) |id| {
                if (id & published == 0) registered += 1;
            }
        }
        // A constant table getter embeds absolute offsets in the static arena.
        // Reserve against the frozen watermark and validate it at commit.
        if (local.static_end != parent.static_end) {
            if (local.static_getter_fns.count() != 0) return;
            var tables = local.const_rodata_cache.valueIterator();
            const before = registered;
            while (tables.next()) |data| if (data.* == .slice_getter) {
                registered += 1;
            };
            if (before == registered) return;
            slot.static_end = local.static_end;
        }
        slot.functions = local.module.functions.items;
        if (local.lazy_vtables.items.len != 0 or local.module.vtable_entries.items.len != 0 or local.fn_specs.items.len != registered or local.args_iter_ty != parent.args_iter_ty or local.args_os_iter_ty != parent.args_os_iter_ty or local.byte_matches_ty != parent.byte_matches_ty) return;
        // The body uses a slot index, independent of the final table layout.
        // Replay first uses against all tables visible at this FIFO position.
        slot.live_slots = local.live_vtable_slots;
        // The next job can grow the closure list before the owner joins.
        // Capture arrays remain in this wave's arena, independent of the list.
        slot.closures = try a.dupe(lower.ClosureRecord, local.closures.items[slot.closure_start..]);
        slot.symbols_from = w.ws;
        slot.source = w.tc;
        slot.keys = try a.alloc(Discovery, local.fn_specs.items.len);
        slot.ids = try a.alloc(FnId, slot.keys.len);
        slot.specs = try a.alloc(?*const MonoFnSpec, slot.keys.len);
        @memset(slot.specs, null);
        var it = local.mono_map.iterator();
        while (it.next()) |entry| {
            const key = entry.key_ptr.*;
            // IDs beyond the frozen prefix are worker-local, even if the
            // same numeric ID is assigned by an earlier publication.
            const known = if (key.self_ty < self.type_count and
                for (key.type_args) |ty| {
                    if (ty >= self.type_count) break false;
                } else true) parent.mono_map.get(key) else null;
            const signature = &local.fn_specs.items[entry.value_ptr.*];
            if (known == null and self.sharedSignature(signature, w.ws.interner.first_local)) {
                const copy = try a.create(MonoFnSpec);
                copy.* = signature.*;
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
        inline for (helper_fields, 0..) |field, i| {
            if (@field(local, field)) |id| {
                if (id & published == 0) slot.keys[id] = .{ .cached = i };
            }
        }
        if (slot.static_end != null) {
            var tables = local.const_rodata_cache.iterator();
            while (tables.next()) |entry| switch (entry.value_ptr.*) {
                .slice_getter => |getter| slot.keys[getter.fn_id] = .{ .table = .{ .item = entry.key_ptr.*, .ty = getter.ty, .count = getter.count } },
                .none, .rodata => {},
            };
        }
        slot.data = local.module.rodata.items;
        slot.alignment = local.module.rodata_alignment;
        slot.externs = local.module.extern_syms.items;
        slot.symbols = try a.alloc(u32, slot.externs.len);
        slot.result = try finishBuilderFromArena(&scratch.builder, self.gpa);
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

    fn registerResolved(self: *Wave, key: lower.MonoKey, spec: *const MonoFnSpec) !FnId {
        const out = self.out;
        const a = self.gpa;
        const item = key.item_id;
        const name = self.res.items.items(.name)[item];
        const id: FnId = @intCast(out.fn_abis.items.len);
        const abi = try computeFnAbiFromSpec(self.tc, item, id, spec);
        try out.module.functions.append(a, .{ .name = self.ws.interner.get(name) });
        try out.fn_abis.append(a, abi);
        try out.fn_specs.append(a, spec.*);
        try out.mono_map.put(a, key, id);
        _ = try out.fn_by_item.getOrPutValue(a, item, id);
        if (self.res.items.items(.kind)[item] == .fn_def) _ = try out.fn_by_name.getOrPutValue(a, name, id);
        try out.work_queue.append(a, id);
        return id;
    }

    fn importType(self: *Wave, slot: *Slot, ty: lower.TypeId) !?lower.TypeId {
        // A closure can be a generic argument. Mark its local ID until all
        // keys have passed validation and the owner can assign the final ID.
        if (ty >= self.type_count) for (slot.closures) |record| {
            if (ty == record.closure_ty) return record.closure_ty | published;
        };
        const src = slot.source;
        if (ty < self.type_count) return ty;
        if (ty >= src.types.len) return null;
        const row = src.types.get(ty);
        // A reference may wrap a newly instantiated nominal type. Only
        // recurse down older IDs, never through a cycle or local closure.
        if ((row.tag == .ref_imm or row.tag == .ref_mut) and row.b == 0 and row.a < ty and row.a >= self.type_count and
            (src.types.items(.tag)[row.a] == .struct_ty or src.types.items(.tag)[row.a] == .enum_ty))
        {
            const inner = try self.importType(slot, row.a) orelse return null;
            return try self.tc.internRef(self.gpa, inner, row.tag == .ref_mut);
        }
        if (row.tag != .struct_ty and row.tag != .enum_ty)
            return self.tc.importLowerType(self.gpa, src, self.type_count, ty);

        // Recreate nominal instances by their declaration and arguments.
        // Never publish a worker's layout indices or anonymous structures.
        const item = if (row.tag == .struct_ty) src.structs.items(.item_id)[row.a] else src.enums.items(.item_id)[row.a];
        if (item >= self.res.items.len) return null;
        var subst = if (row.tag == .struct_ty) src.structs.items(.subst)[row.a] else src.enums.items(.subst)[row.a];
        if (subst.aliases != null or subst.self_owner_sym != self.res.items.items(.name)[item]) return null;
        var key = typeck.GenericTypeKey{ .item_id = item };
        for (subst.args[0..subst.len], 0..) |arg, i| key.setTypeArg(i, arg);
        for (subst.const_args[0..subst.const_len], 0..) |arg, i| key.setConstArg(i, arg);
        if (src.lookupGeneric(key) != ty) return null;
        const interner = &slot.symbols_from.interner;
        for (subst.args[0..subst.len], 0..) |*arg, i| {
            arg.* = try self.tc.importLowerType(self.gpa, src, self.type_count, arg.*) orelse return null;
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

    fn publish(self: *Wave, slot: *Slot) !bool {
        if (slot.static_end != null and self.out.static_end != self.static_start) return false;
        const first = self.out.closures.items.len;
        const src = slot.source;
        for (slot.closures) |*record| {
            if (record.macro_ast != null or record.subst.aliases != null or record.use_aliases.items.len != 0 or record.self_ty >= self.type_count or record.subst.self_ty >= self.type_count) return false;
            for (record.subst.args[0..record.subst.len]) |ty| if (ty >= self.type_count) return false;
            for (record.local_glob_enums.items) |ty| if (ty >= self.type_count) return false;
            for (&record.bound_inputs) |*ty| ty.* = try self.tc.importLowerType(self.gpa, src, self.type_count, ty.*) orelse return false;
            record.bound_output = try self.tc.importLowerType(self.gpa, src, self.type_count, record.bound_output) orelse return false;
            if (record.parse_target) |target| {
                record.parse_target = try self.tc.importLowerType(self.gpa, src, self.type_count, target) orelse return false;
                continue;
            }
            var names: [64]SymId = undefined;
            var types: [64]lower.TypeId = undefined;
            const n = record.captures.items.len;
            if (n > names.len) return false;
            const start = src.structs.items(.field_start)[src.types.items(.a)[record.env_struct_ty]];
            for (record.captures.items, 0..) |*capture, i| {
                capture.ty = try self.tc.importLowerType(self.gpa, src, self.type_count, capture.ty) orelse return false;
                if (capture.name.index() >= slot.symbols_from.interner.first_local) capture.name = try self.ws.interner.intern(self.gpa, slot.symbols_from.interner.get(capture.name));
                names[i] = capture.name;
                types[i] = try self.tc.importLowerType(self.gpa, src, self.type_count, src.fields.items(.ty)[start + i]) orelse return false;
            }
            record.env_struct_ty = try self.tc.createAnonStruct(self.gpa, try self.ws.interner.intern(self.gpa, "__closure_env"), names[0..n], types[0..n]);
        }
        for (slot.keys) |*discovery| switch (discovery.*) {
            .known, .helper, .cached => {},
            .table => |*key| {
                if (self.out.const_rodata_cache.contains(key.item)) return false;
                key.ty = try self.tc.importLowerType(self.gpa, src, self.type_count, key.ty) orelse return false;
            },
            .structural => |*key| key.ty = try self.importType(slot, key.ty) orelse return false,
            .item => |*key| {
                key.self_ty = try self.importType(slot, key.self_ty) orelse return false;
                for (&key.type_args) |*ty| ty.* = try self.importType(slot, ty.*) orelse return false;
            },
            .closure => |*key| {
                if (key.closure_id >= slot.closure_start) key.closure_id = @intCast(first + (key.closure_id - slot.closure_start));
                key.ret_ty = try self.importType(slot, key.ret_ty) orelse return false;
                for (&key.arg_tys) |*ty| ty.* = try self.importType(slot, ty.*) orelse return false;
            },
        };
        try self.out.closures.ensureUnusedCapacity(self.gpa, slot.closures.len);
        for (slot.closures, 0..) |record, i| {
            var copy = record;
            copy.closure_ty = try self.tc.internClosure(self.gpa, @intCast(first + i), copy.env_struct_ty);
            copy.use_aliases = .empty;
            copy.captures = try record.captures.clone(self.gpa);
            errdefer copy.captures.deinit(self.gpa);
            copy.local_glob_enums = try record.local_glob_enums.clone(self.gpa);
            self.out.closures.appendAssumeCapacity(copy);
            for (slot.keys) |*entry| switch (entry.*) {
                .known, .helper, .cached, .table => {},
                .structural => |*key| {
                    if (key.ty == (record.closure_ty | published)) key.ty = copy.closure_ty;
                },
                .item => |*key| {
                    if (key.self_ty == (record.closure_ty | published)) key.self_ty = copy.closure_ty;
                    for (&key.type_args) |*ty| {
                        if (ty.* == (record.closure_ty | published)) ty.* = copy.closure_ty;
                    }
                },
                .closure => |*key| {
                    if (key.ret_ty == (record.closure_ty | published)) key.ret_ty = copy.closure_ty;
                    for (&key.arg_tys) |*ty| {
                        if (ty.* == (record.closure_ty | published)) ty.* = copy.closure_ty;
                    }
                },
            };
        }
        if (slot.static_end) |end| self.out.static_end = end;
        const module = &self.out.module;
        const start = module.functions.items.len;
        for (slot.keys, slot.ids, slot.functions, slot.specs) |discovery, *id, *func, signature| id.* = switch (discovery) {
            .table => |table| blk: {
                const name = try self.ws.interner.intern(self.gpa, func.name);
                const new = try self.addHelper(func);
                module.functions.items[new].name = self.ws.interner.get(name);
                try self.out.const_rodata_cache.put(self.gpa, table.item, .{ .slice_getter = .{ .ty = table.ty, .count = table.count, .fn_id = new } });
                break :blk new;
            },
            .known => |id_in_prefix| id_in_prefix,
            .structural => |key| self.out.structural_fns.get(key) orelse blk: {
                const new = try self.addHelper(func);
                try self.out.structural_fns.put(self.gpa, key, new);
                break :blk new;
            },
            .helper => |h| self.out.helpers.get(h) orelse blk: {
                const new = try self.addHelper(func);
                self.out.helpers.set(h, new);
                break :blk new;
            },
            .cached => |i| blk: {
                inline for (helper_fields, 0..) |field, j| if (i == j) {
                    const cache = &@field(self.out, field);
                    if (cache.* == null) cache.* = try self.addHelper(func);
                    break :blk cache.*.?;
                };
                unreachable;
            },
            .item => |key| self.out.mono_map.get(key) orelse if (signature) |spec| try self.registerResolved(key, spec) else try lower_traits.ensureMonoFnWithConsts(self.gpa, self.ws, self.res, self.tc, self.out, key.item_id, key.self_ty, key.type_args, key.const_args),
            .closure => |key| try lower.ensureClosureFn(self.gpa, self.ws, self.res, self.tc, self.out, key.closure_id, &key.arg_tys, key.ret_ty, key.abi),
        };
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
        const base = try module.addAlignedRodata(self.gpa, slot.data, slot.alignment);
        for (slot.externs, slot.symbols) |name, *id| id.* = try module.internExternSym(self.gpa, name);
        for (module.functions.items[start..]) |*func| if (func.insts.len > 0) {
            relocate(slot, func, base);
        };
        relocate(slot, &slot.result.?, base);
        module.functions.items[slot.id] = slot.result.?;
        slot.result = null;
        return true;
    }

    fn addHelper(self: *Wave, func: *const ssa.Function) !FnId {
        try self.out.module.functions.ensureUnusedCapacity(self.gpa, 1);
        const copy = try @import("../../../ir/verify_packet.zig").cloneFunction(self.gpa, func);
        return appendRuntimeHelper(self.gpa, self.out, copy, func.param_count, func.ret_type);
    }
    fn relocate(slot: *Slot, func: *ssa.Function, base: u32) void {
        const insts = func.insts.slice();
        for (insts.items(.op), insts.items(.aux), insts.items(.lhs)) |op, *aux, *lhs| {
            switch (op) {
                .call, .fn_ptr => aux.* = if (aux.* & published != 0) aux.* & ~published else slot.ids[aux.*],
                .str_ptr => lhs.* = if (lhs.* & published != 0) lhs.* & ~published else lhs.* + base,
                .extern_addr => lhs.* = slot.symbols[lhs.*],
                else => {},
            }
        }
    }
};

/// Lower a registered FnId with the same augmented resolver and module as
/// registration. The caller owns traversal of newly queued dependencies.
pub fn lowerSingleFunction(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tctx: *typeck.TypeContext, out: *LoweredModule, opts: LowerOptions, fn_id: FnId) !void {
    if (fn_id >= out.fn_specs.items.len) return error.UnknownFunction;
    if (out.module.functions.items[fn_id].blocks.items.len != 0) return;
    const arena = try gpa.create(BuilderArena);
    defer gpa.destroy(arena);
    arena.init(gpa);
    defer arena.deinit();
    var scratch = FnScratch{ .arena = arena };
    defer scratch.deinit(gpa);
    if (try buildBody(gpa, ws, res, tctx, out, opts, fn_id, &scratch))
        out.module.functions.items[fn_id] = try finishBuilderFromArena(&scratch.builder, gpa);
}

fn buildBody(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tctx: *typeck.TypeContext, out: *LoweredModule, opts: LowerOptions, fn_id: FnId, scratch: *FnScratch) !bool {
    // Lowering can grow fn_specs. Snapshot only the live parameters before it moves.
    const queued = &out.fn_specs.items[fn_id];
    var spec: MonoFnSpec = undefined;
    inline for (comptime std.meta.fieldNames(MonoFnSpec)) |field| {
        if (comptime !std.mem.eql(u8, field, "params")) @field(spec, field) = @field(queued, field);
    }
    @memcpy(spec.params[0..spec.param_len], queued.params[0..spec.param_len]);
    const abi = out.fn_abis.items[fn_id];
    const result = switch (spec.kind) {
        .fn_item => lowerFunctionBody(gpa, ws, res, tctx, out, spec, abi, opts, scratch),
        .closure => lowerClosureBody(gpa, ws, res, tctx, out, spec, abi, opts, scratch),
        .runtime_helper => return false,
    };
    result catch |err| {
        if (err == error.OutOfMemory) return err;
        const path = ws.interner.get(ws.files.items(.path)[spec.file_id]);
        const name = if (spec.kind == .closure) "closure" else ws.interner.get(res.items.items(.name)[spec.item_id]);
        if (opts.collect_errors <= 1) {
            if (opts.print_error and !opts.json_errors)
                std.debug.print("blaze: lower error {s} in {s}::{s}\n", .{ @errorName(err), path, name });
            return err;
        }
        if (out.diagnostics.items.len >= opts.collect_errors) return false;
        try out.addDiagnostic(gpa, .{ .kind = @errorName(err), .file = path, .fn_name = name, .line = 1, .col = 1 });
        return false;
    };
    return true;
}

pub fn computeFnAbiFromSpec(tctx: *const typeck.TypeContext, item_id: ItemId, fn_id: FnId, spec: *const MonoFnSpec) !FnAbi {
    const ret_ty = spec.ret_ty;
    const has_sret = tctx.isAggregate(ret_ty) or isPairType(tctx, ret_ty);
    var pcount: u8 = if (has_sret) 1 else 0;
    for (spec.params[0..spec.param_len]) |p| {
        if (p.ty == typeck.TY_VOID) continue;
        if (isPairType(tctx, p.ty)) {
            pcount += 2;
        } else {
            pcount += 1;
        }
    }
    if (pcount > max_ssa_params) return error.TooManyParams;
    const ssa_ret: IrType = if (has_sret or ret_ty == typeck.TY_VOID or ret_ty == typeck.TY_NEVER)
        .void
    else if (isPtrType(tctx, ret_ty))
        .ptr
    else
        .u64;

    return .{
        .item_id = item_id,
        .fn_id = fn_id,
        .has_sret = has_sret,
        .ret_ty = ret_ty,
        .ssa_param_count = pcount,
        .ssa_ret_type = ssa_ret,
    };
}

// The JIT invokes a void callback without parameters. A Result-returning
// Rust test requires a hidden return buffer and must fail when it returns Err.
pub fn emitTestEntry(gpa: Allocator, tctx: *typeck.TypeContext, abi: FnAbi, opts: LowerOptions, path: ?TestPath) !ssa.Function {
    if (abi.ssa_param_count != @intFromBool(abi.has_sret)) return error.UnsupportedConstruct;
    var b = try ssa.SsaBuilder.init(gpa, "_blaze_test_entry", &.{}, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    if (path) |p| {
        const argv = try b.stackAlloc(24, 8);
        try b.store64(argv, try b.strPtr(p.offset, p.len), 0);
        try b.store64(argv, try b.constU64(0), 8);
        try b.store64(argv, try b.constU64(0), 16); // empty envp
        const globals = try b.globalAddr(0);
        try b.store64(globals, try b.constU64(1), 0);
        try b.store64(globals, argv, 8);
    }
    if (!abi.has_sret) {
        _ = try b.call(abi.fn_id, abi.ssa_ret_type, &.{});
        try b.ret(null);
        return b.finish();
    }
    if (tctx.types.items(.tag)[abi.ret_ty] != .result_ty) return error.UnsupportedConstruct;
    const layout = tctx.layoutOf(abi.ret_ty);
    const slot = try b.stackAlloc(layout.size, layout.@"align");
    _ = try b.call(abi.fn_id, .void, &.{slot});
    const failed = try b.createBlock();
    const passed = try b.createBlock();
    try b.branch(try b.load64(slot, 0), failed, passed);
    b.switchToBlock(failed);
    try b.sealBlock(failed);
    try emitExit(&b, opts, .void, try b.constU64(101));
    b.switchToBlock(passed);
    try b.sealBlock(passed);
    try b.ret(null);
    return b.finish();
}

pub fn emitExit(b: *ssa.SsaBuilder, opts: LowerOptions, ret: IrType, exit_code: ValueId) !void {
    if (opts.mode == .sfi) {
        // Loads are not side-effect roots in SSA. Keep the guard read live
        // through a terminator, including in functions with no return value.
        const status = if (ret == .void) null else try b.bitOr(exit_code, try b.constU64(0xDEAD_0000_0000_0000));
        const guard = try b.sfiLoad64(try b.constU64(0xFFFF_FFF8));
        const zero = try b.createBlock();
        const nonzero = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, guard, try b.constU64(0)), zero, nonzero);
        b.switchToBlock(zero);
        try b.sealBlock(zero);
        try b.ret(status);
        b.switchToBlock(nonzero);
        try b.sealBlock(nonzero);
        return b.ret(status);
    }
    if (opts.test_panic_addr != 0) {
        const target = try b.constTyped(.ptr, opts.test_panic_addr);
        _ = try b.callIndirect(target, .void, &.{exit_code});
    } else if (opts.mode == .native) {
        _ = try b.syscall(1, &.{exit_code});
    }
    try b.ret(if (ret == .void) null else try b.constU64(0));
}

pub fn emitMachoEntryWrapper(gpa: Allocator, tctx: *typeck.TypeContext, main_id: FnId, main_abi: FnAbi) !ssa.Function {
    const expected_params: u8 = if (main_abi.has_sret) 1 else 0;
    if (main_abi.ssa_param_count != expected_params) return error.UnsupportedConstruct;
    // Darwin LC_MAIN passes `x0 = argc`, `x1 = argv`. Capture into `__DATA,__bss` slots 0 & 8!
    var b = try ssa.SsaBuilder.init(gpa, "_blaze_entry", &.{ .u64, .ptr }, .u64);
    defer b.deinit();

    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);

    const argc = try b.param(0);
    const argv = try b.param(1);
    const g = try b.globalAddr(0);
    try b.store64(g, argc, 0);
    try b.store64(g, argv, 8);

    const exit_code = if (main_abi.has_sret) blk: {
        const layout = tctx.layoutOf(main_abi.ret_ty);
        const sret_slot = try b.stackAlloc(@max(layout.size, 8), @max(layout.@"align", 8));
        _ = try b.call(main_id, .void, &.{sret_slot});
        if (tctx.types.items(.tag)[main_abi.ret_ty] == .result_ty) {
            const zero = try b.constU64(0);
            const failed = try b.cmp(.cmp_ne, try b.load64(sret_slot, 0), zero);
            break :blk try b.select(.u64, failed, try b.constU64(1), zero);
        }
        break :blk try b.constU64(0);
    } else if (main_abi.ssa_ret_type == .void) blk: {
        _ = try b.call(main_id, .void, &.{});
        break :blk try b.constU64(0);
    } else blk: {
        break :blk try b.call(main_id, main_abi.ssa_ret_type, &.{});
    };
    _ = try b.syscall(1, &.{exit_code}); // Darwin SYS_exit = 1
    try b.ret(exit_code);
    return b.finish();
}

// ============================================================================
// Function & Closure Body Lowerer
// ============================================================================

const BuilderArena = struct {
    slab: [128 * 1024]u8 align(16),
    fba: std.heap.FixedBufferAllocator,
    overflow: std.heap.ArenaAllocator,
    used_overflow: bool,

    fn init(self: *BuilderArena, gpa: Allocator) void {
        self.fba = std.heap.FixedBufferAllocator.init(&self.slab);
        self.overflow = std.heap.ArenaAllocator.init(gpa);
        self.used_overflow = false;
    }

    fn deinit(self: *BuilderArena) void {
        self.overflow.deinit();
    }

    fn reset(self: *BuilderArena) void {
        self.fba.reset();
        if (self.used_overflow) {
            _ = self.overflow.reset(.{ .retain_with_limit = 256 * 1024 });
            self.used_overflow = false;
        }
    }

    pub fn allocator(self: *BuilderArena) Allocator {
        return .{ .ptr = self, .vtable = &.{ .alloc = alloc, .resize = resize, .remap = remap, .free = free } };
    }

    fn alloc(ctx: *anyopaque, len: usize, alignment: std.mem.Alignment, ra: usize) ?[*]u8 {
        const self: *BuilderArena = @ptrCast(@alignCast(ctx));
        if (self.fba.allocator().rawAlloc(len, alignment, ra)) |ptr| return ptr;
        self.used_overflow = true;
        return self.overflow.allocator().rawAlloc(len, alignment, ra);
    }

    inline fn owner(ctx: *anyopaque, buf: []u8) Allocator {
        const self: *BuilderArena = @ptrCast(@alignCast(ctx));
        return if (self.fba.ownsPtr(buf.ptr)) self.fba.allocator() else self.overflow.allocator();
    }

    fn resize(ctx: *anyopaque, buf: []u8, alignment: std.mem.Alignment, len: usize, ra: usize) bool {
        return owner(ctx, buf).rawResize(buf, alignment, len, ra);
    }

    fn remap(ctx: *anyopaque, buf: []u8, alignment: std.mem.Alignment, len: usize, ra: usize) ?[*]u8 {
        return owner(ctx, buf).rawRemap(buf, alignment, len, ra);
    }

    fn free(ctx: *anyopaque, buf: []u8, alignment: std.mem.Alignment, ra: usize) void {
        owner(ctx, buf).rawFree(buf, alignment, ra);
    }
};

pub fn finishBuilderFromArena(b: *ssa.SsaBuilder, gpa: Allocator) !ssa.Function {
    // Switching to the current block flushes pending stores on the scratch allocator.
    b.switchToBlock(b.current_block);
    for (0..b.blocks.items.len) |i| {
        if (!b.blocks.items[i].sealed) try b.sealBlock(@intCast(i));
    }
    // finish now only needs independent temporaries and durable output storage.
    const saved = b.allocator;
    b.allocator = gpa;
    defer b.allocator = saved;
    return b.finish();
}

pub const FnScratch = struct {
    arena: *BuilderArena,
    builder: ssa.SsaBuilder = undefined,
    lists: FnLists = .{},

    pub fn begin(self: *FnScratch, lowerer: *FnLowerer) !void {
        // Reserve in the resettable slab before interleaved allocations
        // force the instruction columns to move on every growth step.
        const b = &lowerer.b;
        try b.insts.ensureTotalCapacity(b.allocator, 256);
        try b.blocks.ensureTotalCapacity(b.allocator, 16);
        self.lists.exchange(lowerer);
    }

    pub fn end(self: *FnScratch, lowerer: *FnLowerer) void {
        // The arena owns every builder allocation until the queue iteration ends.
        self.builder = lowerer.b;
        self.lists.exchange(lowerer);
    }

    fn deinit(self: *FnScratch, gpa: Allocator) void {
        self.lists.deinit(gpa);
    }
};

pub const FnLists = struct {
    node_stack: @FieldType(FnLowerer, "node_stack") = .empty,
    locals: @FieldType(FnLowerer, "locals") = .empty,
    use_aliases: @FieldType(FnLowerer, "use_aliases") = .empty,
    local_glob_enums: @FieldType(FnLowerer, "local_glob_enums") = .empty,
    loops: @FieldType(FnLowerer, "loops") = .empty,
    held_locks: @FieldType(FnLowerer, "held_locks") = .empty,
    iterators: @FieldType(FnLowerer, "iterators") = .empty,
    adapters: @FieldType(FnLowerer, "adapters") = .empty,
    mutated_locals: std.AutoHashMapUnmanaged(SymId, void) = .empty,
    slot_locals: @FieldType(FnLowerer, "slot_locals") = .empty,

    pub fn exchange(self: *FnLists, lowerer: *FnLowerer) void {
        inline for (comptime std.meta.fieldNames(FnLists)) |field_name| {
            std.mem.swap(@FieldType(FnLists, field_name), &@field(self, field_name), &@field(lowerer, field_name));
            @field(self, field_name).clearRetainingCapacity();
        }
    }

    fn deinit(self: *FnLists, gpa: Allocator) void {
        inline for (comptime std.meta.fieldNames(FnLists)) |field_name|
            @field(self, field_name).deinit(gpa);
    }
};
