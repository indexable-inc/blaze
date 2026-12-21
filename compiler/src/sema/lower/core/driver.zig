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
    var reported = false;
    var effective = opts;
    if (opts.json_errors or opts.collect_errors > 1) effective.print_error = false;
    return lowerWorkspaceImpl(gpa, ws, res, tctx, effective, &reported) catch |err| {
        if (opts.json_errors and !reported)
            std.debug.print("{f}\n", .{std.json.fmt(Diagnostic{ .kind = @errorName(err) }, .{})});
        return err;
    };
}

fn lowerWorkspaceImpl(
    gpa: Allocator,
    ws: *workspace.Workspace,
    original: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    opts: LowerOptions,
    reported: *bool,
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
    out.array_methods_start = original.items.len;
    try lower_traits.registerArrays(gpa, ws, &local);
    defer if (local.items.len != original.items.len) local.items.deinit(gpa);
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
    for (res.topo_order.items) |item_id| {
        if (kinds[item_id] != .fn_def) continue;
        const fi = file_ids[item_id];
        const ast = &ws.files.items(.ast)[fi];
        if (ast.fnInfo(ast_nodes[item_id]).body == parser.null_node) continue;
        if (std.mem.eql(u8, ws.interner.get(names[item_id]), "main")) {
            const is_root = (ws.crates.len > 0 and ws.crates.items(.root_file)[0] == fi);
            if (main_item == null or is_root) {
                main_item = item_id;
            }
        }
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

    if (out.work_queue.items.len == 0) return error.NoFunctionsToLower;

    // 2. Drain demand-driven work queue (FIFO) until transitive closure of reachable items is lowered!
    if (kinds.len >= 1024) {
        const capacity: u32 = @intCast(@min(kinds.len / 8, 4096));
        try out.fn_specs.ensureTotalCapacity(gpa, capacity);
        try out.fn_by_item.ensureTotalCapacity(gpa, capacity);
        try out.fn_by_name.ensureTotalCapacity(gpa, capacity);
    }
    var lease: ?pool.SharedPoolLease = null;
    defer if (lease) |l| l.release();
    var slots: []Slot = &.{};
    defer {
        for (slots) |*slot| slot.arena.deinit();
        gpa.free(slots);
    }
    // Arbitrary callers can supply a single-threaded arena for durable IR.
    const parallel = opts.jobs != 1 and (gpa.vtable == std.heap.smp_allocator.vtable or
        (@import("builtin").link_libc and gpa.vtable == std.heap.c_allocator.vtable));
    var next: usize = 0;
    while (next < out.work_queue.items.len) {
        const pending = out.work_queue.items.len - next;
        if (!parallel or pending < 8) {
            defer arena.reset();
            const id = out.work_queue.items[next];
            if (try buildBody(gpa, ws, res, tctx, &out, opts, id, &scratch))
                out.module.functions.items[id] = try finishBuilderFromArena(&scratch.builder, gpa);
            next += 1;
            continue;
        }
        if (lease == null) {
            lease = try pool.acquirePool(std.Io.Threaded.global_single_threaded.io(), opts.jobs);
            slots = try gpa.alloc(Slot, @min(72, lease.?.pool.threadCount() * 4));
            for (slots) |*slot| slot.arena.init(gpa);
        }
        const count = @min(pending, slots.len);
        var wave = Wave{ .gpa = gpa, .ws = ws, .res = res, .out = &out, .slots = slots[0..count] };
        defer {
            scratch.arena = arena;
            scratch.scan = null;
        }
        for (wave.slots, 0..) |*slot, i| {
            slot.id = out.work_queue.items[next + i];
            slot.scan = .{};
            slot.failure = null;
            slot.result = null;
            slot.builder = null;
        }
        defer for (wave.slots) |*slot| {
            if (slot.result) |*f| f.deinit(gpa);
            slot.arena.reset();
        };
        lease.?.pool.parallelForLpt(count, &wave, Wave.prepare);
        // Type inference, interning and discovery publish in FIFO order.
        for (wave.slots) |*slot| {
            if (slot.failure) |err| return err;
            scratch.arena = &slot.arena;
            scratch.scan = &slot.scan;
            if (try buildBody(gpa, ws, res, tctx, &out, opts, slot.id, &scratch)) slot.builder = scratch.builder;
        }
        lease.?.pool.parallelForLpt(count, &wave, Wave.finish);
        for (wave.slots) |*slot| {
            if (slot.failure) |err| return err;
            if (slot.result) |f| {
                out.module.functions.items[slot.id] = f;
                slot.result = null;
            }
        }
        next += count;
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
const Scan = @import("body.zig").Scan;

// Each builder borrows its own slab until the finish barrier. Never retain
// pointers into the growing queue or specialization tables across buildBody.
const Slot = struct {
    arena: BuilderArena,
    id: FnId,
    scan: Scan,
    builder: ?ssa.SsaBuilder,
    failure: ?anyerror,
    result: ?ssa.Function,
};
const Wave = struct {
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    out: *LoweredModule,
    slots: []Slot,
    fn prepare(self: *Wave, i: usize, _: *pool.WorkerCtx) void {
        const slot = &self.slots[i];
        const spec = &self.out.fn_specs.items[slot.id];
        if (spec.kind != .fn_item or self.out.body_scan_cache.contains(spec.item_id)) return;
        slot.scan.prepare(slot.arena.allocator(), self.ws, self.res, spec) catch |err| {
            slot.failure = err;
        };
    }
    fn finish(self: *Wave, i: usize, _: *pool.WorkerCtx) void {
        const slot = &self.slots[i];
        if (slot.builder) |*builder| {
            slot.result = finishBuilderFromArena(builder, self.gpa) catch |err| {
                slot.failure = err;
                return;
            };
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
    scan: ?*const Scan = null,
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
