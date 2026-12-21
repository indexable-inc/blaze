const lower = @import("../../../lower.zig");
const lower_traits = @import("../../traits.zig");
const ensureMonoFn = lower.ensureMonoFn;
const appendRuntimeHelper = lower.appendRuntimeHelper;
const std = lower.std;
const Allocator = lower.Allocator;
const parser = lower.parser;
const workspace = lower.workspace;
const resolve = lower.resolve;
const typeck = lower.typeck;
const SymId = lower.SymId;
const ItemId = lower.ItemId;
const FnId = lower.FnId;
const NONE = lower.NONE;
const Diagnostic = lower.Diagnostic;
const LowerOptions = lower.LowerOptions;
const MonoFnSpec = lower.MonoFnSpec;
const LoweredModule = lower.LoweredModule;
const TestPath = lower.TestPath;
const pool = @import("../../../../fast/work_pool.zig");
const functions = @import("functions.zig");
pub const lowerSingleFunction = functions.lowerSingleFunction;
pub const computeFnAbiFromSpec = functions.computeFnAbiFromSpec;
pub const emitTestEntry = functions.emitTestEntry;
pub const emitExit = functions.emitExit;
pub const emitMachoEntryWrapper = functions.emitMachoEntryWrapper;
pub const finishBuilderFromArena = functions.finishBuilderFromArena;
pub const FnScratch = functions.FnScratch;
pub const FnLists = functions.FnLists;
const Worker = @import("wave.zig").Worker;
const Slot = @import("wave.zig").Slot;
const BodyJob = @import("wave.zig").BodyJob;
const Wave = @import("wave.zig").Wave;
const publish = @import("publish.zig").publish;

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
    return lowerConfigured(gpa, ws, res, tctx, opts, exports, profile, null);
}

const Verified = @import("../../../../store/dep_fn_cache.zig").Verified;
const Registry = std.AutoHashMapUnmanaged(FnId, *const Verified);

/// The caller owns the verified packs through splice. Lookup must match the
/// dependency ValId, canonical path, full concrete substitution, target and
/// tier. Return null for ambiguous identities or unavailable transitive code.
pub const PrecompiledDepFns = struct {
    context: *const anyopaque,
    lookup: *const fn (*const anyopaque, workspace.CrateId, *const MonoFnSpec, *const typeck.TypeContext) anyerror!?*const Verified,

    fn resolveItem(self: PrecompiledDepFns, ws: *const workspace.Workspace, tc: *const typeck.TypeContext, spec: *const MonoFnSpec) !?*const Verified {
        if (spec.kind != .fn_item or spec.file_id >= ws.files.len) return null;
        const owner = ws.files.items(.crate_id)[spec.file_id];
        if (owner == 0 or owner >= ws.crates.len) return null;
        return self.lookup(self.context, owner, spec, tc);
    }
};

/// Keep the side table with its module: registered FnIds are declarations
/// whose bodies must come from the pack before ordinary SSA code generation.
pub const SpliceModule = struct {
    lowered: LoweredModule,
    precompiled_dep_fns: Registry,

    pub fn deinit(self: *SpliceModule, gpa: Allocator) void {
        self.precompiled_dep_fns.deinit(gpa);
        self.lowered.deinit(gpa);
    }
};

pub fn lowerWithPrecompiledDeps(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tctx: *typeck.TypeContext, opts: LowerOptions, exports: ?*std.ArrayList(FnId), profile: ?*Profile, precompiled_dep_fns: PrecompiledDepFns) !SpliceModule {
    if (opts.mode != .native) return error.UnsupportedPrecompiledMode;
    var deps = DepQueue{ .source = precompiled_dep_fns };
    errdefer deps.registry.deinit(gpa);
    const lowered = try lowerConfigured(gpa, ws, res, tctx, opts, exports, profile, &deps);
    return .{ .lowered = lowered, .precompiled_dep_fns = deps.registry };
}

const DepQueue = struct {
    source: PrecompiledDepFns,
    registry: Registry = .empty,
    scanned: usize = 0,

    // Only the owner filters newly appended work. Preserve both FIFO order
    // among misses and every already assigned FnId, including recursive calls.
    fn filter(self: *DepQueue, gpa: Allocator, ws: *const workspace.Workspace, tc: *const typeck.TypeContext, out: *LoweredModule) !void {
        const queue = out.work_queue.items;
        for (queue[self.scanned..]) |id| {
            const spec = &out.fn_specs.items[id];
            if (try self.source.resolveItem(ws, tc, spec)) |verified| {
                try self.registry.putNoClobber(gpa, id, verified);
                const abi = out.fn_abis.items[id];
                const decl = &out.module.functions.items[id];
                decl.ret_type = abi.ssa_ret_type;
                decl.param_count = abi.physicalCount();
                const params = lower.buildParamIrTypes(tc, spec, abi);
                @memcpy(decl.param_types[0..decl.param_count], params[0..decl.param_count]);
            } else {
                queue[self.scanned] = id;
                self.scanned += 1;
            }
        }
        out.work_queue.shrinkRetainingCapacity(self.scanned);
    }
};

fn lowerConfigured(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tctx: *typeck.TypeContext, opts: LowerOptions, exports: ?*std.ArrayList(FnId), profile: ?*Profile, deps: ?*DepQueue) !LoweredModule {
    var reported = false;
    var effective = opts;
    if (opts.json_errors or opts.collect_errors > 1) effective.print_error = false;
    return lowerWorkspaceImpl(gpa, ws, res, tctx, effective, &reported, exports, profile, deps) catch |err| {
        if (opts.json_errors and !reported)
            std.debug.print("{f}\n", .{std.json.fmt(Diagnostic{ .kind = @errorName(err) }, .{})});
        return err;
    };
}

// Block declarations already have nominal IDs. Index their methods
// before workers start, keeping the resolver's shared tables immutable.
fn registerBlockMethods(gpa: Allocator, scratch: Allocator, ws: *workspace.Workspace, res: *resolve.ResolveResult) !void {
    if (res.block_types.count() == 0) return;
    var visited: std.AutoHashMapUnmanaged(resolve.BlockNode, void) = .empty;
    var cloned = false;
    var cloned_traits = false;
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
            if (info.is_negative or info.self_ty == parser.null_node or tags[info.self_ty] != .ty_path) continue;
            const start = lhs[info.self_ty];
            if (rhs[info.self_ty] != start + 1) continue;
            const symbol = ws.interner.lookup(resolve.tokText(src, lexed, start)) orelse continue;
            const owner = res.blockType(fi, block, symbol) orelse continue;
            const scope = res.items.items(.scope)[owner];
            var trait: SymId = .empty;
            if (info.trait_ty != parser.null_node) {
                if (tags[info.trait_ty] != .ty_path) continue;
                const token_tags = lexed.tokens.items(.tag);
                const start_tok = lhs[info.trait_ty];
                const first = start_tok + @as(u32, @intFromBool(token_tags[start_tok] == .colon_colon));
                const end = rhs[info.trait_ty];
                var leaf = first;
                while (leaf + 2 < end and token_tags[leaf + 1] == .colon_colon) leaf += 2;
                if (leaf + 1 != end or token_tags[leaf] != .ident) continue;
                trait = try ws.interner.intern(gpa, resolve.tokText(src, lexed, leaf));
                if (!cloned_traits) {
                    res.trait_impls = try res.trait_impls.clone(scratch);
                    res.first_impl = try res.first_impl.clone(scratch);
                    res.item_trait_methods = try res.item_trait_methods.clone(scratch);
                    res.next_method = try res.next_method.clone(scratch);
                    cloned_traits = true;
                }
                const head = try res.first_impl.getOrPut(scratch, owner);
                try res.trait_impls.append(scratch, .{
                    .scope = scope,
                    .self_type = symbol,
                    .trait_name = trait,
                    .trait_item = res.pathType(ws, fi, scope, first, leaf, trait, null) orelse if (first == leaf) res.lookupType(trait) else null,
                    .next_for_owner = if (head.found_existing) head.value_ptr.* else null,
                    .is_ref_blanket = false,
                    .file_id = fi,
                    .impl_node = node,
                });
                head.value_ptr.* = res.trait_impls.items.len - 1;
            }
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
                if (trait == .empty) {
                    const entry = try res.inherent_methods.getOrPut(scratch, .{ .owner = owner, .name = name });
                    if (entry.found_existing) return error.AmbiguousMethod;
                    entry.value_ptr.* = method;
                } else {
                    const entry = try res.item_trait_methods.getOrPut(scratch, .{ .owner = owner, .name = name });
                    if (entry.found_existing) try res.next_method.put(scratch, method, entry.value_ptr.*);
                    entry.value_ptr.* = method;
                }

                try res.declaring_block.put(scratch, method, block);
                try res.items.append(scratch, .{ .kind = .method_def, .name = name, .scope = scope, .owner_type = symbol, .trait_name = trait, .file_id = fi, .ast_node = member, .impl_node = node, .flags = .{ .resolved = true } });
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
    deps: ?*DepQueue,
) !LoweredModule {
    var scratch = try FnScratch.create(gpa);
    defer scratch.destroy(gpa);
    var out: LoweredModule = .{};
    errdefer out.deinit(gpa);
    errdefer reported.* = out.reported_single;

    var local = original.*;
    var storage = std.heap.ArenaAllocator.init(gpa);
    defer storage.deinit();
    try registerBlockMethods(gpa, storage.allocator(), ws, &local);
    try @import("../../traits/selection.zig").registerRelaxedDefaults(storage.allocator(), ws, &local);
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
    var jobs: std.ArrayList(BodyJob) = .empty;
    defer jobs.deinit(gpa);
    var next: usize = 0;
    while (next < out.work_queue.items.len) {
        if (opts.collect_errors > 1 and out.diagnostics.items.len >= opts.collect_errors) return out;
        if (deps) |cache| {
            try cache.filter(gpa, ws, tctx, &out);
            if (next == out.work_queue.items.len) break;
        }
        const pending = out.work_queue.items.len - next;
        if (!parallel or pending < 16 or out.module.rodata.items.len >= LoweredModule.published or out.fn_specs.items.len >= LoweredModule.published or tctx.types.len >= LoweredModule.published) {
            const begin = if (profile) |p| p.now() else 0;
            defer if (profile) |p| {
                p.serial_count += 1;
                p.serial_ns += p.now() - begin;
            };
            try functions.serial(gpa, ws, res, tctx, &out, opts, out.work_queue.items[next], &scratch);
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
            w.snapshot = .fresh;
        }
        const begin = if (profile) |p| p.now() else 0;
        // Only change dispatch order. Slots, diagnostics and durable IDs
        // retain the original discovery order even when workers steal jobs.
        try jobs.resize(gpa, pending);
        for (jobs.items, out.work_queue.items[next..], 0..) |*job, id, index| {
            const spec = &out.fn_specs.items[id];
            job.* = .{ .index = @intCast(index), .weight = BodyJob.estimate(ws, res, spec) };
        }
        std.mem.sortUnstable(BodyJob, jobs.items, {}, BodyJob.heavier);
        var wave = Wave{ .jobs = jobs.items, .gpa = gpa, .ws = ws, .res = res, .tc = tctx, .out = &out, .opts = opts, .workers = workers, .slots = slots, .start = next, .static_start = @max(16, out.static_end), .type_count = tctx.types.len };
        wave.opts.print_error = false;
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
            if (slot.result != null and try publish(&wave, slot)) continue;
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
            try functions.serial(gpa, ws, res, tctx, &out, opts, slot.id, &scratch);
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

test "BZFN lowering skips the verified dependency body and preserves the caller and misses" {
    const dep = @import("../../../../store/dep_fn_cache.zig");
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "dep.rs", .data = "#![no_core]\npub fn cached(x: u64) -> u64 { x } pub fn fresh() -> u64 { 1 }" });
    const path = try tmp.dir.realPathFileAlloc(t.io, "dep.rs", a);
    var ws = try workspace.Workspace.loadFromSourceWithOptions(a, t.io, "root", "#![no_core]\nfn main() -> u64 { dep::cached(dep::fresh()) }", .{ .deps = &.{.{ .name = "dep", .path = path }} });
    defer ws.deinit(a);
    var res = try resolve.resolveWorkspace(a, &ws);
    defer res.deinit(a);
    var tc = try typeck.checkWorkspace(a, &ws, &res);
    defer tc.deinit(a);
    const config: dep.Config = .{ .dep_valid = @splat(1), .target = @import("../../../../store/jit_image.zig").target_tag, .opt_tier = 1 };
    const store: dep.Store = .{ .io = t.io, .dir = tmp.dir };
    const name = "dep::cached";
    try store.save(a, config, &.{.{
        .path = name,
        .mono = @splat(0),
        .rodata = &.{},
        .entry = .{ .compiled_key = config.key(name, @splat(0)), .words = &.{0xd65f03c0}, .summary = .{} },
    }});
    var pack = (try store.load(a, config)) orelse return error.MissingPack;
    defer pack.deinit();
    const Context = struct {
        cached: SymId,
        res: *const resolve.ResolveResult,
        hit: *const Verified,

        fn lookup(raw: *const anyopaque, owner: workspace.CrateId, spec: *const MonoFnSpec, _: *const typeck.TypeContext) !?*const Verified {
            const self: *const @This() = @ptrCast(@alignCast(raw));
            try t.expect(owner != 0);
            return if (self.res.items.items(.name)[spec.item_id] == self.cached) self.hit else null;
        }
    };
    const ctx = Context{ .cached = ws.interner.lookup("cached") orelse return error.MissingName, .res = &res, .hit = pack.lookup(name, @splat(0)) orelse return error.MissingFunction };
    var result = try lowerWithPrecompiledDeps(a, &ws, &res, &tc, .{}, null, null, .{ .context = &ctx, .lookup = Context.lookup });
    defer result.deinit(a);
    try t.expectEqual(1, result.precompiled_dep_fns.count());
    try t.expectEqual(3, result.lowered.module.functions.items.len);
    for (result.lowered.module.functions.items, 0..) |f, id| {
        if (std.mem.eql(u8, f.name, "cached")) {
            try t.expectEqual(0, f.insts.len);
            try t.expectEqual(1, f.param_count);
            try t.expectEqual(ctx.hit, result.precompiled_dep_fns.get(@intCast(id)));
        } else try t.expect(f.insts.len > 0);
    }
}

/// Source ownership survives pruning via the same origin map as debug info.
/// A machine leaf need not be a lowering leaf: even dead expressions can
/// discover more work or intern data, so retain discovery and hash its result.
pub fn matchRegistryLeaves(cache: *@import("../../../../store/dep_fn_cache.zig").Build, ws: *const workspace.Workspace, out: *const LoweredModule, origins: []const u32) !void {
    try cache.prepare(out.module.functions.items.len);
    for (0..@min(origins.len, out.module.functions.items.len)) |i| {
        const id = origins[i];
        if (id >= out.fn_specs.items.len) continue;
        const spec = &out.fn_specs.items[id];
        if (spec.kind != .fn_item or spec.file_id >= ws.files.len) continue;
        const owner = ws.files.items(.crate_id)[spec.file_id];
        const pack = ws.dep_packs.getPtr(owner) orelse continue;
        const rows = pack.owner.extent.rows;
        if (rows.len != 1) return error.InvalidDepPack;
        try cache.consider(rows[0].id, &out.module, i);
    }
}
