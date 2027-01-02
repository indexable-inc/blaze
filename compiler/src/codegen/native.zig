//! Shared eager pipeline for native executables and in-memory images.
const std = @import("std");
const A = std.mem.Allocator;
const ssa = @import("../ir/ssa/mod.zig");
const saved = @import("native_store.zig");
pub const Options = saved.Options;
pub const PackShelf = saved.Shelf;
pub const TestFiles = saved.TestFiles;
const arm = @import("aarch64/module.zig");
const executable = @import("executable.zig");
const Image = executable.Image;
const opt = @import("../ir/opt.zig");
const Io = std.Io;
const heap = std.heap;
const json = std.json;
const mem = std.mem;

/// The ladder and single-module clients have one slot. A project names each
/// output separately so that its test programs do not evict one another.
pub fn compile(
    a: A,
    io: Io,
    home: []const u8,
    target: executable.Target,
    input: *const ssa.Module,
    hits: *usize,
) !Image {
    return build(a, io, home, target, input, hits, .{ .name = "module" });
}

const explain = @import("../ir/explain.zig");
pub const extra_symbols = opt.max_clones;
pub const Explanation = explain.Explanation;

pub fn buildExplained(
    a: A,
    io: Io,
    home: ?[]const u8,
    target: executable.Target,
    input: *const ssa.Module,
    hits: *usize,
    options: saved.Options,
    ex: ?*Explanation,
) !Image {
    if (ex == null) return build(a, io, home, target, input, hits, options);
    hits.* = 0;
    return generate(a, target, input, options.goal, null, ex);
}

pub fn build(
    a: A,
    io: Io,
    home: ?[]const u8,
    target: executable.Target,
    input: *const ssa.Module,
    hits: *usize,
    options: saved.Options,
) !Image {
    return measured(a, io, home, target, input, hits, options, null);
}

pub const Inventory = saved.Inventory;

pub fn measured(
    a: A,
    io: Io,
    home: ?[]const u8,
    target: executable.Target,
    input: *const ssa.Module,
    hits: *usize,
    options: saved.Options,
    inventory: ?*Inventory,
) !Image {
    hits.* = 0;
    // Its functions are quick to write and name each other by number, so none are kept.
    if (home == null or target == .wasm32) return generate(a, target, input, options.goal, null, null);
    const dir = home.?;
    var session: Session = .{
        .io = io,
        .home = dir,
        .target = @tagName(target),
        .cpu = target.features(),
        .options = options,
    };
    defer session.deinit();
    return generate(
        a,
        target,
        input,
        options.goal,
        .{ .session = &session, .hits = hits, .inventory = inventory },
        null,
    );
}

pub fn emit(a: A, target: executable.Target, input: *const ssa.Module, goal: Goal) !Image {
    return generate(a, target, input, goal, null, null);
}

const Cache = struct { session: *Session, hits: *usize, inventory: ?*Inventory };

fn generate(
    a: A,
    target: executable.Target,
    input: *const ssa.Module,
    goal: Goal,
    cache: ?Cache,
    ex: ?*Explanation,
) !Image {
    defer @import("regalloc_check.zig").reportTime();
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    var source = input.*;
    var out: Io.Writer.Allocating = undefined;
    if (ex) |log| {
        out = .init(a);
        try @import("explain_module.zig").write(scratch, &out.writer, log, input, target);
        source.traces = try scratch.alloc(explain.Trace, log.symbols.len);
        // It shows every function that was asked for, also one that the program does without.
        source.entries = null;
        for (source.traces.?, log.symbols, 0..) |*t, name, i| {
            t.* = .{
                .enabled = mem.find(u8, name, log.filter) != null,
                .original = if (i < input.functions.items.len) &input.functions.items[i] else null,
            };
        }
    }
    // A caller that brings traces of its own reads them afterwards.
    defer if (ex != null) for (source.traces.?) |*t| t.arena.deinit();
    try explain.Trace.capture(&source, "input");
    const session = if (cache) |c| c.session else null;
    const defer_build_local = goal == .build and target != .wasm32 and ex == null;
    var timer = @import("../accel/platform.zig").Timer.start();
    const module = try optimizeCached(
        scratch,
        a,
        if (ex != null) &source else input,
        goal,
        target.vectors(),
        session,
        defer_build_local,
    );
    timer.lap("native optimize");
    const cpu = target.features();
    var saved_store: ?saved.Store = if (session) |s|
        try .open(scratch, s.io, s.home, s.options, target, cpu, &module)
    else
        null;
    const store = if (saved_store) |*s| s else null;
    if (cache) |c| saved_store.?.inventory = c.inventory;
    timer.lap("native open");
    defer timer.report("native generate");
    defer if (cache) |c| {
        c.hits.* = saved_store.?.pack.hits;
    };
    const x86 = @import("x86_64.zig");
    const order_functions = goal == .speed;
    const image: Image = switch (target) {
        .aarch64_macos => .{ .aarch64_macos = try arm.compileStoredWithOptions(
            a,
            &module,
            .native,
            cpu,
            store,
            .{ .order_functions = order_functions, .build_local_opt = defer_build_local },
        ) },
        .aarch64_linux => .{ .aarch64_linux = try arm.compileStoredWithOptions(
            a,
            &module,
            .linux,
            cpu,
            store,
            .{ .order_functions = order_functions, .build_local_opt = defer_build_local },
        ) },
        .x86_64_linux => .{ .x86_64_linux = try x86.compileStoredWithOptions(
            a,
            &module,
            .native,
            cpu,
            store,
            .{ .order_functions = order_functions, .build_local_opt = defer_build_local },
        ) },
        .x86_64_windows => .{
            .x86_64_windows = try x86.compileStoredWithOptions(
                a,
                &module,
                .native_windows,
                cpu,
                store,
                .{ .order_functions = order_functions, .build_local_opt = defer_build_local },
            ),
        },
        .wasm32 => .{ .wasm32 = try @import("wasm.zig").compileModule(a, &module) },
    };
    if (ex) |log| {
        try explain.Trace.capture(&module, "native");
        switch (image) {
            .wasm32 => return error.GapExplainTarget,
            inline else => |machine| {
                try @import("explain_module.zig").check(scratch, input, machine);
                try explain.write(a, &out, log, &module, @tagName(goal), target.triple(), machine);
            },
        }
    }
    return image;
}

/// What every build does: marked leaves in place of their calls, and vectors. The input keeps its columns.
pub fn prepare(a: A, temp: A, input: *const ssa.Module) !ssa.Module {
    return prepareFor(a, temp, input, executable.host_vectors);
}

fn prepareFor(a: A, temp: A, input: *const ssa.Module, vectors: bool) !ssa.Module {
    var view = try opt.inlineSingle(a, input);
    try explain.Trace.capture(&view, "inline");
    try opt.mapModule(a, temp, &view, vectors);
    try explain.Trace.capture(&view, "vector");
    return view;
}

test "rust.mono native functions survive renaming and reordering but invalidate on body or metadata changes" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var storage = heap.ArenaAllocator.init(t.allocator);
    defer storage.deinit();
    const a = storage.allocator();
    const home = try dir.dir.realPathFileAlloc(t.io, ".", a);
    const Case = struct {
        value: u64 = 7,
        name: []const u8 = "",
        cold: bool = false,
        hint: bool = false,
        first: bool = true,
        hits: usize,
    };
    var previous: ?[]const Inventory.Function = null;
    for ([_]Case{
        .{ .hits = 0 },
        .{ .hits = 2, .first = false, .name = "other" },
        .{ .hits = 1, .value = 8 },
        // A caller keeps its values elsewhere around a call that is rare, so it is made again as well.
        .{ .hits = 0, .cold = true },
        // Returning to the non-cold variant hits the retained rows from earlier builds.
        .{ .hits = 2 },
        // Once the caller itself is a leaf, changing just its callee
        // must invalidate both entries.
        .{ .hint = true, .value = 9, .hits = 0 },
        .{ .hint = true, .value = 9, .hits = 2 },
        .{ .hint = true, .value = 10, .hits = 0 },
    }) |case| {
        var m: ssa.Module = .{};
        var leaf = try ssa.SsaBuilder.init(a, case.name, &.{}, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        try leaf.ret(try leaf.constU64(case.value));
        var f = try leaf.finish();
        f.attrs.cold = case.cold;
        if (case.hint) f.attrs.inlining = .hint;
        const id: ssa.FnId = @intFromBool(!case.first);
        var caller = try ssa.SsaBuilder.init(a, "caller", &.{}, .u64);
        defer caller.deinit();
        caller.switchToBlock(try caller.createBlock());
        try caller.ret(try caller.call(id, .u64, &.{}));
        if (case.first) _ = try m.addFunction(a, f);
        _ = try m.addFunction(a, try caller.finish());
        if (!case.first) _ = try m.addFunction(a, f);
        const view = try opt.inlineSingle(a, &m);
        const expected = try arm.compileModule(a, &view, .native, executable.Target.aarch64_macos.features());
        var hits: usize = 0;
        var inv: Inventory = .{ .a = a };
        const actual = (try measured(
            a,
            t.io,
            home,
            .aarch64_macos,
            &m,
            &hits,
            .{ .name = "module" },
            &inv,
        )).aarch64_macos;
        if (case.first and !case.hint and !case.cold) {
            if (previous) |before| {
                try t.expect(!mem.eql(u8, before[0].digest, inv.functions[0].digest));
                try t.expectEqualStrings(before[1].digest, inv.functions[1].digest);
            }
            previous = inv.functions;
        }
        try t.expectEqual(case.hits, hits);
        try t.expectEqualStrings(case.name, m.functions.items[id].name);
        try t.expectEqualSlices(u32, expected.words.items, actual.words.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
    }
}

test "rust.mono native files reject damage and other targets and keep only the edits outside the base" {
    const Rows = struct {
        const Hash = std.crypto.hash.sha2.Sha256;
        count: usize = 0,
        sum: Hash = Hash.init(.{}),

        fn emit(ctx: *anyopaque, domain: [32]u8, key: [32]u8, bytes: []const u8) void {
            const rows: *@This() = @ptrCast(@alignCast(ctx));
            rows.count += 1;
            rows.sum.update(&domain);
            rows.sum.update(&key);
            rows.sum.update(bytes);
        }
    };
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var m: ssa.Module = .{};
    for (0..20) |i| {
        var b = try ssa.SsaBuilder.init(a, "", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(if (i == 0) try b.call(1, .u64, &.{}) else try b.constU64(i));
        _ = try m.addFunction(a, try b.finish());
    }
    var hits: usize = 0;
    var rows: Rows = .{};
    const options: saved.Options = .{ .name = "module" };
    var inventory: Inventory = .{ .a = a, .stream = .{ .context = &rows, .emit = Rows.emit } };
    for (executable.Target.systems) |target| {
        rows = .{};
        const first = try measured(a, t.io, home, target, &m, &hits, options, &inventory);
        try t.expectEqual(0, hits);
        try t.expectEqual(20, rows.count);
        const cold = rows.sum.finalResult();
        rows = .{};
        const second = try measured(a, t.io, home, target, &m, &hits, options, &inventory);
        try t.expectEqual(20, hits);
        try t.expectEqual(20, rows.count);
        try t.expectEqualSlices(u8, &cold, &rows.sum.finalResult());
        try t.expectEqualSlices(u8, try first.link(a, 0, "m"), try second.link(a, 0, "m"));
        // Retarget a call without moving the caller. Compare patched bytes on every backend.
        const caller = &m.functions.items[0];
        const site = mem.findScalar(ssa.Op, caller.insts.items(.op), .call).?;
        caller.insts.items(.aux)[site] = 3;
        const moved = try compile(a, t.io, home, target, &m, &hits);
        try t.expectEqual(20, hits);
        const fresh = try emit(a, target, &m, .build);
        try t.expectEqualSlices(u8, try fresh.link(a, 0, "m"), try moved.link(a, 0, "m"));
        caller.insts.items(.aux)[site] = 1;
        const store = try saved.Store.open(a, t.io, home, options, target, target.features(), &m);
        const file = store.pack.paths[0];
        const dir = Io.Dir.cwd();
        const base = try dir.readFileAlloc(t.io, file, a, .limited(1 << 20));
        m.functions.items[2].attrs.cold = !m.functions.items[2].attrs.cold;
        _ = try compile(a, t.io, home, target, &m, &hits);
        try t.expectEqual(19, hits);
        try t.expectEqualSlices(u8, base, try dir.readFileAlloc(t.io, file, a, .limited(1 << 20)));
        _ = try compile(a, t.io, home, target, &m, &hits);
        try t.expectEqual(20, hits);
        base[base.len - 1] ^= 1;
        try dir.writeFile(t.io, .{ .sub_path = file, .data = base });
        try dir.writeFile(t.io, .{ .sub_path = store.pack.paths[1], .data = base[0..16] });
        _ = try compile(a, t.io, home, target, &m, &hits);
        try t.expectEqual(0, hits);
    }
}

pub const Goal = saved.Goal;

// The ordinary view borrows unchanged SSA columns. Whole-function passes and
// inlining can rewrite any column, including callees referenced by later calls.
pub fn optimized(a: A, temp: A, input: *const ssa.Module, goal: Goal) !ssa.Module {
    return optimizeCached(a, temp, input, goal, executable.host_vectors, null, false);
}

/// Capture the inliner decisions before the trace arenas disappear. Vector
/// widths come from actual operations in the final SSA, after simplification.
pub fn inspect(a: A, temp: A, input: *const ssa.Module, selected: []const bool, sink: anytype) !void {
    std.debug.assert(input.functions.items.len == selected.len);
    var source = input.*;
    const traces = try a.alloc(explain.Trace, selected.len + extra_symbols);
    source.traces = traces;
    for (traces, 0..) |*t, i| t.* = .{
        .enabled = i < selected.len and selected[i],
        .original = if (i < selected.len) &input.functions.items[i] else null,
    };
    defer for (traces) |*t| t.arena.deinit();
    try explain.Trace.capture(&source, "input");
    const view = try optimized(a, temp, &source, .speed);
    for (selected, 0..) |yes, i| {
        if (!yes) continue;
        for (traces[i].sites.items) |site| try sink.inlined(i, site.callee);
        const f = &view.functions.items[i];
        for (f.insts.items(.op), f.insts.items(.aux), f.insts.items(.ty)) |op, aux, ty| {
            const packet = if (ty.isVector()) ty else if (op == .v128 or op == .vector)
                (ssa.VectorOp.decode(aux) orelse continue).packet() orelse continue
            else
                continue;
            try sink.width(i, packet.byteWidth() / packet.lane().byteWidth());
        }
    }
}

const Session = @import("optimized.zig").Session;

/// Copies any surviving module buffers that may reside in a temporary optimization arena into `a`.
fn copySurvivingModule(a: A, view: *ssa.Module, input: *const ssa.Module) !void {
    const funcs = try view.functions.clone(a);
    for (funcs.items) |*f| {
        if (!f.absent()) f.* = try f.clone(a);
        if (f.name.len != 0) f.name = try a.dupe(u8, f.name);
    }
    view.functions = funcs;
    view.extern_sym_map = .empty;
    // When `opt.reach(a, view, .all)` did not close data areas (skipped or fixed), re-home any
    // module-level slices that optimization replaced in the temporary arena before mutating them.
    if (!opt.passes.runs(.reach) or view.fixed.items.len != 0) {
        if (view.rodata.items.len != 0 and view.rodata.items.ptr != input.rodata.items.ptr) {
            view.rodata = try view.rodata.clone(a);
        }
        if (view.globals.items.len != 0 and view.globals.items.ptr != input.globals.items.ptr) {
            view.globals = try view.globals.clone(a);
        }
        if (view.pieces.items.len != 0 and view.pieces.items.ptr != input.pieces.items.ptr) {
            view.pieces = try view.pieces.clone(a);
        }
        if (view.data_pointers.items.len != 0 and view.data_pointers.items.ptr != input.data_pointers.items.ptr) {
            view.data_pointers = try view.data_pointers.clone(a);
        }
        if (view.fixed.items.len != 0 and view.fixed.items.ptr != input.fixed.items.ptr) {
            view.fixed = try view.fixed.clone(a);
        }
        if (view.vtable_entries.items.len != 0 and view.vtable_entries.items.ptr != input.vtable_entries.items.ptr) {
            view.vtable_entries = try view.vtable_entries.clone(a);
        }
        view.devirt = .{};
        if (view.definitions.items.len != 0 and view.definitions.items.ptr != input.definitions.items.ptr) {
            view.definitions = try view.definitions.clone(a);
        }
        if (view.extern_syms.items.len != 0 and view.extern_syms.items.ptr != input.extern_syms.items.ptr) {
            view.extern_syms = try view.extern_syms.clone(a);
        }
    }
    if (view.extern_syms.items.ptr != input.extern_syms.items.ptr) {
        for (view.extern_syms.items) |*sym| sym.* = try a.dupe(u8, sym.*);
    }
}

fn clearFnDevirtTagsCow(
    out_a: A,
    f: *ssa.Function,
    idx: usize,
    borrowed_from: ?*const ssa.Module,
) A.Error!void {
    if (f.absent()) return;
    const ops = f.insts.items(.op);
    const old_aux = f.insts.items(.aux);
    var first_tag: ?usize = null;
    for (ops, old_aux, 0..) |op, aux, i| {
        if (op == .load32 and aux != ssa.NONE) {
            first_tag = i;
            break;
        }
    }
    const start = first_tag orelse return;
    const shared = if (borrowed_from) |src|
        idx < src.functions.items.len and
            old_aux.ptr == src.functions.items[idx].insts.items(.aux).ptr
    else
        true;
    if (shared) f.insts = try f.insts.clone(out_a);
    for (f.insts.items(.op)[start..], f.insts.items(.aux)[start..]) |op, *aux| {
        if (op == .load32 and aux.* != ssa.NONE) aux.* = ssa.NONE;
    }
}

/// Removes per-site `load32.aux` tags in parallel without mutating columns borrowed from `borrowed_from`.
fn clearDevirtTagsCow(a: A, module: *ssa.Module, borrowed_from: ?*const ssa.Module) A.Error!void {
    if (module.devirt.sites.len == 0) return;
    const funcs = module.functions.items;
    const chunk_fns: usize = 512;
    const lease = if (funcs.len >= chunk_fns)
        @import("../fast/work_pool.zig").acquireSharedPool() catch null
    else
        null;
    defer if (lease) |owned| owned.release();
    if (lease) |owned| {
        const workers = owned.pool;
        const n_chunks = funcs.len / chunk_fns + @intFromBool(funcs.len % chunk_fns != 0);
        var output: ssa.jobs.Output = .{ .child = a };
        var lane_err: [64]?A.Error = @splat(null);
        const Clear = struct {
            funcs: []ssa.Function,
            borrowed_from: ?*const ssa.Module,
            output: *ssa.jobs.Output,
            lane_err: *[64]?A.Error,

            fn run(ctx: *const @This(), chunk: usize, wc: *@import("../fast/work_pool.zig").WorkerCtx) void {
                if (ctx.lane_err[wc.worker_id] != null) return;
                const out_a = ctx.output.lane(wc.worker_id);
                const lo = chunk * chunk_fns;
                const hi = @min(lo + chunk_fns, ctx.funcs.len);
                for (lo..hi) |idx| {
                    clearFnDevirtTagsCow(out_a, &ctx.funcs[idx], idx, ctx.borrowed_from) catch |err| {
                        ctx.lane_err[wc.worker_id] = err;
                        return;
                    };
                }
            }
        };
        const ctx: Clear = .{
            .funcs = funcs,
            .borrowed_from = borrowed_from,
            .output = &output,
            .lane_err = &lane_err,
        };
        workers.parallelForSteal(n_chunks, &ctx, Clear.run);
        for (lane_err[0..workers.threadCount()]) |maybe_err| if (maybe_err) |err| return err;
        return;
    }
    for (funcs, 0..) |*f, idx| try clearFnDevirtTagsCow(a, f, idx, borrowed_from);
}

/// `a` is an arena.
fn optimizeCached(
    a: A,
    temp: A,
    input: *const ssa.Module,
    goal: Goal,
    vectors: bool,
    reuse: ?*Session,
    defer_build_local: bool,
) !ssa.Module {
    if (goal == .build) {
        // Keep the pre-inline pruned function table in a short-lived arena so it is released
        // right after `reach(.all)` replaces `vtable_entries` and `data_pointers` in `a`.
        var prune_arena: ?heap.ArenaAllocator = if (input.entries != null)
            heap.ArenaAllocator.init(heap.smp_allocator)
        else
            null;
        defer if (prune_arena) |*pa| pa.deinit();
        var view = if (input.entries != null) blk: {
            const pa = prune_arena.?.allocator();
            var pruned = input.*;
            pruned.functions = try input.functions.clone(pa);
            // Prune unreachable functions before inlining so dead code is never rewritten.
            try opt.reach(pa, &pruned, .functions);
            break :blk try opt.inlineSingle(a, &pruned);
        } else try opt.inlineSingle(a, input);
        try clearDevirtTagsCow(a, &view, input);
        view.devirt = .{};
        try opt.reach(a, &view, .all);
        if (!defer_build_local) {
            try opt.mapModule(a, temp, &view, vectors);
            const lease = try ssa.jobs.lease(view.functions.items.len, 0);
            defer if (lease) |owned| owned.release();
            const team = if (lease) |owned| owned.pool else null;
            try opt.optimizeBuildModule(a, &view, team);
            _ = try opt.stackColoring(a, &view, &.{}, true, team);
        } else if (vectors) {
            try opt.mapModuleNonDeferrable(a, temp, &view);
        }
        return view;
    }
    const isolated = goal == .speed and input.entries != null;
    var opt_arena: ?heap.ArenaAllocator = if (isolated) heap.ArenaAllocator.init(heap.smp_allocator) else null;
    defer if (opt_arena) |*oa| oa.deinit();
    const work_a = if (opt_arena) |*oa| oa.allocator() else a;
    var view = switch (goal) {
        .build => unreachable,
        .speed => try prepareFor(work_a, temp, input, vectors),
        // Substituting tiny marked leaves often removes a whole call sequence.
        .size => try opt.inlineSingle(work_a, input),
    };
    try opt.reach(work_a, &view, .functions);
    _ = try opt.settle(&view);
    try explain.Trace.capture(&view, "inline");
    const constants = view.rodata.items.len;
    const kept = if (reuse) |s| s.kept() else null;
    if (goal == .speed) {
        _ = try opt.optimizeModuleWithOptions(work_a, &view, .{ .kept = kept, .borrowed = true, .vectors = vectors });
    } else {
        try ssa.Devirt.clearTagsCow(work_a, &view, input);
        view.devirt = .{};
        try opt.compactModule(work_a, &view, kept);
    }
    if (reuse) |s| try s.finish();
    // The tables that the optimizer made.
    const tables = mem.alignForward(usize, constants, 8);
    if (view.entries != null and view.rodata.items.len > tables)
        try view.pieces.append(work_a, .{
            .at = @intCast(tables),
            .len = @intCast(view.rodata.items.len - tables),
            .alignment = 8,
            .global = false,
        });
    try opt.reach(a, &view, .all);
    if (isolated) try copySurvivingModule(a, &view, input);
    try @import("forward.zig").run(a, &view);
    return view;
}

test "rust.mono optimization goals keep the stored program intact" {
    const t = std.testing;
    var storage = heap.ArenaAllocator.init(t.allocator);
    defer storage.deinit();
    const a = storage.allocator();
    var m: ssa.Module = .{};
    var leaf = try ssa.SsaBuilder.init(a, "scale", &.{.u64}, .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    const six = try leaf.add(try leaf.constU64(2), try leaf.constU64(4));
    try leaf.ret(try leaf.mul(try leaf.param(0), six));
    const id = try m.addFunction(a, try leaf.finish());
    var caller = try ssa.SsaBuilder.init(a, "caller", &.{}, .u64);
    defer caller.deinit();
    caller.switchToBlock(try caller.createBlock());
    try caller.ret(try caller.call(id, .u64, &.{try caller.constU64(7)}));
    _ = try m.addFunction(a, try caller.finish());

    for ([_]Goal{ .speed, .size, .build }) |goal| {
        const view = try optimized(a, t.allocator, &m, goal);
        try ssa.validateModule(a, &view);
        const funcs = view.functions.items;
        const ret = funcs[1].terminator(0).lhs;
        if (goal == .speed) {
            try t.expectEqual(ssa.Op.const_u64, funcs[1].insts.items(.op)[ret]);
            try t.expectEqual(42, funcs[1].constValueAt(ret));
        } else {
            try t.expectEqual(ssa.Op.call, funcs[1].insts.items(.op)[ret]);
            try t.expect(funcs[0].insts.len < m.functions.items[0].insts.len);
        }
        try t.expect(mem.findScalar(ssa.Op, m.functions.items[0].insts.items(.op), .add) != null);
        try t.expect(mem.findScalar(ssa.Op, m.functions.items[1].insts.items(.op), .call) != null);
    }

    m.functions.items[0].attrs.inlining = .hint;
    const small = try optimized(a, t.allocator, &m, .size);
    try ssa.validateModule(a, &small);
    const folded = small.functions.items[1];
    const result = folded.terminator(0).lhs;
    try t.expectEqual(ssa.Op.const_u64, folded.insts.items(.op)[result]);
    try t.expectEqual(42, folded.constValueAt(result));
}

test "rust.mono build local opt promotes loop stack slots, simplifies cfg, and matches unoptimized semantics" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Sum 0..n using stack_alloc counter and accumulator plus a forwarding jump block.
    var b = try ssa.SsaBuilder.init(a, "sum_loop", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const bridge = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();

    b.switchToBlock(entry);
    const n = try b.param(0);
    const i_slot = try b.stackAlloc(8, 8);
    const acc_slot = try b.stackAlloc(8, 8);
    try b.store64(i_slot, try b.constU64(0), 0);
    try b.store64(acc_slot, try b.constU64(0), 0);
    try b.jump(bridge);

    b.switchToBlock(bridge);
    try b.jump(head);

    b.switchToBlock(head);
    const cur_i = try b.load64(i_slot, 0);
    try b.branch(try b.cmp(.cmp_ult, cur_i, n), body, exit);

    b.switchToBlock(body);
    const cur_acc = try b.load64(acc_slot, 0);
    const next_acc = try b.add(cur_acc, cur_i);
    const step = try b.add(try b.constU64(0), try b.constU64(1));
    const next_i = try b.add(cur_i, step);
    try b.store64(acc_slot, next_acc, 0);
    try b.store64(i_slot, next_i, 0);
    try b.jump(head);

    b.switchToBlock(exit);
    try b.ret(try b.load64(acc_slot, 0));

    var m: ssa.Module = .{};
    const orig_id = try m.addFunction(a, try b.finish());
    var opted = try m.functions.items[orig_id].clone(a);
    try opt.optimizeBuildFunc(a, &opted, t.allocator, null);
    try ssa.validateFunc(a, &opted, null);

    // Both non-escaping loop slots must be promoted to SSA PHIs and removed, and the empty bridge block collapsed.
    try t.expectEqual(@as(?usize, null), mem.findScalar(ssa.Op, opted.insts.items(.op), .stack_alloc));
    try t.expect(opted.blocks.items.len < m.functions.items[orig_id].blocks.items.len);

    // Semantics match across multiple inputs.
    for ([_]u64{ 0, 1, 5, 25 }) |input_n| {
        var vm0 = ssa.Interp.init(a, &m, .{});
        var vm1 = ssa.Interp.init(a, &m, .{});
        const want = try (try vm0.run(&m.functions.items[orig_id], &.{.{ .word = input_n }})).bits();
        const got = try (try vm1.run(&opted, &.{.{ .word = input_n }})).bits();
        try t.expectEqual(want, got);
    }
}

test "rust.mono speed runs the module pipeline on ordinary native functions" {
    const t = std.testing;
    var storage = heap.ArenaAllocator.init(t.allocator);
    defer storage.deinit();
    const a = storage.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "groups", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.udiv(try b.param(0), try b.constU64(7)));
    _ = try m.addFunction(a, try b.finish());
    const fast = try optimized(a, t.allocator, &m, .speed);
    try ssa.validateModule(a, &fast);
    const ops = fast.functions.items[0].insts.items(.op);
    try t.expect(mem.findScalar(ssa.Op, ops, .udiv) == null);
    try t.expect(mem.findScalar(ssa.Op, ops, .umulh) != null);
    try t.expect(mem.findScalar(ssa.Op, m.functions.items[0].insts.items(.op), .udiv) != null);
}

test "rust.mono parallel size cleanup preserves shared input across workers" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "shared", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.add(try b.constU64(11), try b.constU64(31)));
    const original = try b.finish();
    for (0..64) |_| _ = try m.addFunction(a, original);
    const small = try optimized(a, t.allocator, &m, .size);
    for (small.functions.items) |*f| {
        const value = f.terminator(0).lhs;
        try t.expectEqual(ssa.Op.const_u64, f.insts.items(.op)[value]);
        try t.expectEqual(42, f.constValueAt(value));
    }
    try t.expectEqual(ssa.Op.add, original.insts.items(.op)[original.terminator(0).lhs]);
}

test "rust.mono reuse optimized callers across private edits but track callee heat" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const digest = ssa.digest;
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]Goal{ .speed, .size }) |goal| {
        var session: Session = .{
            .home = home,
            .io = t.io,
            .target = "aarch64_macos",
            .cpu = .{},
            .options = .{ .name = "calls", .goal = goal },
        };
        for (0..4) |step| {
            var m: ssa.Module = .{};
            var leaf = try ssa.SsaBuilder.init(a, "leaf", &.{.u64}, .u64);
            defer leaf.deinit();
            leaf.switchToBlock(try leaf.createBlock());
            try leaf.ret(try leaf.add(try leaf.param(0), try leaf.constU64(if (step == 0) 11 else 13)));
            var f = try leaf.finish();
            f.attrs.inlining = .never;
            f.attrs.cold = step >= 2;
            _ = try m.addFunction(a, f);
            for (0..24) |i| {
                var b = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                try b.ret(try b.add(try b.call(0, .u64, &.{try b.param(0)}), try b.constU64(i)));
                _ = try m.addFunction(a, try b.finish());
            }
            session.hits = 0;
            const actual = try optimizeCached(a, t.allocator, &m, goal, executable.host_vectors, &session, false);
            const expected = try optimized(a, t.allocator, &m, goal);
            try t.expectEqual(expected.functions.items.len, actual.functions.items.len);
            for (expected.functions.items, actual.functions.items) |*x, *y| {
                try t.expectEqual(digest.of(x), digest.of(y));
            }
            const hits: usize = switch (step) {
                0 => 0,
                1 => 24,
                2 => if (goal == .speed) 0 else 24,
                3 => 25,
                else => unreachable,
            };
            try t.expectEqual(hits, session.hits);
        }
    }
}

test "rust.mono parallel optimizer cache tracks callee profile count changes without races" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const digest = ssa.digest;
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var session: Session = .{
        .home = home,
        .io = t.io,
        .target = "x86_64_linux",
        .cpu = .{},
        .options = .{ .name = "pgo_cache", .goal = .speed },
    };
    const counts = [_][2]u64{ .{ 5000, 5 }, .{ 5000, 5 }, .{ 5, 5000 }, .{ 5, 5000 } };
    const expected_hits = [_]usize{ 0, 74, 0, 74 };
    for (counts, expected_hits) |pair, want_hits| {
        var m: ssa.Module = .{};
        for (0..2) |k| {
            var leaf = try ssa.SsaBuilder.init(a, "leaf", &.{.u64}, .u64);
            defer leaf.deinit();
            leaf.switchToBlock(try leaf.createBlock());
            try leaf.ret(try leaf.add(try leaf.param(0), try leaf.constU64(k + 1)));
            var f = try leaf.finish();
            f.attrs.inlining = .never;
            f.profile_count = pair[k];
            _ = try m.addFunction(a, f);
        }
        for (0..24) |i| {
            var b = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const arm_a = try b.createBlock();
            const arm_b = try b.createBlock();
            const join = try b.createBlock();
            b.switchToBlock(entry);
            const x = try b.param(0);
            try b.branch(x, arm_a, arm_b);
            b.switchToBlock(arm_a);
            try b.writeVar(0, arm_a, try b.call(0, .u64, &.{x}));
            try b.jump(join);
            b.switchToBlock(arm_b);
            try b.writeVar(0, arm_b, try b.call(1, .u64, &.{x}));
            try b.jump(join);
            b.switchToBlock(join);
            try b.ret(try b.add(try b.readVar(0, join), try b.constU64(i)));
            _ = try m.addFunction(a, try b.finish());
        }
        session.hits = 0;
        const actual = try optimizeCached(a, t.allocator, &m, .speed, executable.host_vectors, &session, false);
        const expected = try optimized(a, t.allocator, &m, .speed);
        try t.expectEqual(expected.functions.items.len, actual.functions.items.len);
        for (expected.functions.items, actual.functions.items) |*x, *y| {
            try t.expectEqual(digest.of(x), digest.of(y));
        }
        try t.expectEqual(want_hits, session.hits);
    }
}

test "rust.mono PGO inliner cache invalidates cleanly when profile counts flip and matches uncached" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const digest = ssa.digest;
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const Case = struct {
        caller: u64,
        a_cnt: u64,
        b_cnt: u64,
        a_cold: bool,
        b_cold: bool,
        expect_hit: bool,
        expect_a_inlined: bool,
        expect_b_inlined: bool,
    };
    const cases = [_]Case{
        .{
            .caller = 5000,
            .a_cnt = 5000,
            .b_cnt = 0,
            .a_cold = false,
            .b_cold = true,
            .expect_hit = false,
            .expect_a_inlined = true,
            .expect_b_inlined = false,
        },
        .{
            .caller = 5000,
            .a_cnt = 5000,
            .b_cnt = 0,
            .a_cold = false,
            .b_cold = true,
            .expect_hit = true,
            .expect_a_inlined = true,
            .expect_b_inlined = false,
        },
        .{
            .caller = 5000,
            .a_cnt = 0,
            .b_cnt = 5000,
            .a_cold = true,
            .b_cold = false,
            .expect_hit = false,
            .expect_a_inlined = false,
            .expect_b_inlined = true,
        },
        .{
            .caller = 5000,
            .a_cnt = 0,
            .b_cnt = 5000,
            .a_cold = true,
            .b_cold = false,
            .expect_hit = true,
            .expect_a_inlined = false,
            .expect_b_inlined = true,
        },
        .{
            .caller = 0,
            .a_cnt = 0,
            .b_cnt = 0,
            .a_cold = false,
            .b_cold = false,
            .expect_hit = false,
            .expect_a_inlined = false,
            .expect_b_inlined = false,
        },
    };
    for ([_]bool{ false, true }) |with_xround| {
        var session: Session = .{
            .home = home,
            .io = t.io,
            .target = "x86_64_linux",
            .cpu = .{},
            .use_cross_round = with_xround,
            .options = .{
                .name = if (with_xround) "pgo_inliner_xround" else "pgo_inliner_cache",
                .goal = .speed,
            },
        };
        defer session.deinit();
        for (cases) |tc| {
            var m: ssa.Module = .{};
            // Two ~204-inst .auto leaves (> default leaf limit 155): inline only when profiled hot.
            for (0..2) |k| {
                var leaf = try ssa.SsaBuilder.init(a, if (k == 0) "leaf_a" else "leaf_b", &.{.u64}, .u64);
                defer leaf.deinit();
                leaf.switchToBlock(try leaf.createBlock());
                var x = try leaf.param(0);
                const mul_k = try leaf.constU64(if (k == 0) 3 else 5);
                for (0..100) |_| {
                    x = try leaf.mul(x, mul_k);
                    x = try leaf.bitXor(x, mul_k);
                }
                try leaf.ret(x);
                var f = try leaf.finish();
                f.profile_count = if (k == 0) tc.a_cnt else tc.b_cnt;
                if (if (k == 0) tc.a_cold else tc.b_cold) {
                    f.attrs.cold = true;
                    f.profile_cold = true;
                }
                _ = try m.addFunction(a, f);
            }
            // Hot loop caller calling both leaf_a and leaf_b inside its loop body.
            var cb = try ssa.SsaBuilder.init(a, "hot_driver", &.{.u64}, .u64);
            defer cb.deinit();
            const entry = try cb.createBlock();
            const head = try cb.createBlock();
            const body = try cb.createBlock();
            const exit = try cb.createBlock();
            cb.switchToBlock(entry);
            const x0 = try cb.param(0);
            try cb.jump(head);
            cb.switchToBlock(head);
            try cb.branch(x0, body, exit);
            cb.switchToBlock(body);
            const r0 = try cb.call(0, .u64, &.{x0});
            const r1 = try cb.call(1, .u64, &.{r0});
            try cb.branch(r1, head, exit);
            cb.switchToBlock(exit);
            try cb.ret(x0);
            var caller = try cb.finish();
            caller.profile_count = tc.caller;
            const caller_id = try m.addFunction(a, caller);

            // Second cold caller so uses == 2 (no sole-use bonus).
            var pin = try ssa.SsaBuilder.init(a, "pin_driver", &.{.u64}, .u64);
            defer pin.deinit();
            pin.switchToBlock(try pin.createBlock());
            const px = try pin.param(0);
            try pin.ret(try pin.call(1, .u64, &.{try pin.call(0, .u64, &.{px})}));
            var pin_fn = try pin.finish();
            pin_fn.attrs.cold = true;
            const pin_id = try m.addFunction(a, pin_fn);

            // In cross-round mode, add 18 untouched sibling entries so flipping the 4 PGO
            // functions stays under the 25% dirty threshold and exercises partial `.xround` replay.
            var entry_list: std.ArrayListUnmanaged(u32) = .empty;
            try entry_list.appendSlice(a, &.{ @intCast(caller_id), @intCast(pin_id) });
            if (with_xround) {
                for (0..18) |k| {
                    var sib = try ssa.SsaBuilder.init(a, "sib", &.{.u64}, .u64);
                    defer sib.deinit();
                    sib.switchToBlock(try sib.createBlock());
                    try sib.ret(try sib.add(try sib.param(0), try sib.constU64(k + 17)));
                    const sib_id = try m.addFunction(a, try sib.finish());
                    try entry_list.append(a, @intCast(sib_id));
                }
                m.entries = entry_list.items;
            }

            session.hits = 0;
            session.cross_round_hits = 0;
            const actual = try optimizeCached(a, t.allocator, &m, .speed, executable.host_vectors, &session, false);
            const expected = try optimized(a, t.allocator, &m, .speed);
            try t.expectEqual(expected.functions.items.len, actual.functions.items.len);
            for (expected.functions.items, actual.functions.items) |*x, *y| {
                try t.expectEqual(digest.of(x), digest.of(y));
            }
            if (!with_xround) {
                if (tc.expect_hit) {
                    try t.expect(session.hits > 0);
                } else {
                    try t.expectEqual(@as(usize, 0), session.hits);
                }
            } else if (tc.expect_hit) {
                try t.expect(session.cross_round_hits > 0);
            }
            const got_caller = &actual.functions.items[caller_id];
            var calls_a: usize = 0;
            var calls_b: usize = 0;
            for (got_caller.insts.items(.op), got_caller.insts.items(.aux)) |op, target| {
                if (op != .call) continue;
                if (target == 0) calls_a += 1;
                if (target == 1) calls_b += 1;
            }
            try t.expectEqual(@as(usize, if (tc.expect_a_inlined) 0 else 1), calls_a);
            try t.expectEqual(@as(usize, if (tc.expect_b_inlined) 0 else 1), calls_b);
        }
    }
}

test "rust.mono optimized cache survives ID shifts, caches final round, and invalidates on semantic edits" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const digest = ssa.digest;
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const Case = struct {
        shift: bool = false,
        str_byte: u8 = 'A',
        fixed_byte: u8 = 7,
        sym_name: []const u8 = "custom_ext",
        callee_cold: bool = false,
        expect_hits: usize,
    };
    var session: Session = .{
        .home = home,
        .io = t.io,
        .target = "x86_64_linux",
        .cpu = .{},
        .use_cross_round = false,
        .options = .{ .name = "opt-shifts", .goal = .speed },
    };
    for ([_]Case{
        .{ .expect_hits = 0 },
        // Shift FnIds (+1), rodata (+13), globals (+16), extern_syms (+1) and threads (+1):
        // callee + worker hit in round 0, and worker hits again in final_each (udiv triggers final).
        .{ .shift = true, .expect_hits = 3 },
        // Changing rodata bytes invalidates worker (both round 0 and final), callee still hits.
        .{ .shift = true, .str_byte = 'B', .expect_hits = 1 },
        // Changing fixed global bytes invalidates worker, callee still hits.
        .{ .shift = true, .str_byte = 'B', .fixed_byte = 9, .expect_hits = 1 },
        // Changing extern symbol name invalidates worker, callee still hits.
        .{ .shift = true, .str_byte = 'B', .fixed_byte = 9, .sym_name = "memcpy", .expect_hits = 1 },
        // Changing callee attributes invalidates worker in speed mode, callee itself also misses.
        .{
            .shift = true,
            .str_byte = 'B',
            .fixed_byte = 9,
            .sym_name = "memcpy",
            .callee_cold = true,
            .expect_hits = 0,
        },
    }) |case| {
        var m: ssa.Module = .{};
        if (case.shift) {
            _ = try m.addAlignedRodata(a, "padding_bytes", 1);
            const pad_g = try m.addGlobal(a, &@as([16]u8, @splat(0)), 8);
            try m.pieces.append(a, .{ .at = pad_g, .len = 16, .alignment = 8, .global = true });
            _ = try m.internExternSym(a, "pad_sym");
            var dummy = try ssa.SsaBuilder.init(a, "dummy", &.{}, .u64);
            defer dummy.deinit();
            dummy.switchToBlock(try dummy.createBlock());
            try dummy.ret(try dummy.constU64(99));
            _ = try m.addFunction(a, try dummy.finish());
        }
        const text = try m.addAlignedRodata(a, &.{ case.str_byte, 'x', 'y', 'z' }, 1);
        try m.pieces.append(a, .{ .at = text, .len = 4, .alignment = 1, .global = false });
        const fixed_g = try m.addGlobal(a, &.{ case.fixed_byte, 0, 0, 0, 0, 0, 0, 0 }, 8);
        try m.pieces.append(a, .{ .at = fixed_g, .len = 8, .alignment = 8, .global = true });
        try m.fix(a, fixed_g, 8);
        const sym = try m.internExternSym(a, case.sym_name);
        if (case.shift) {
            try m.placeThreads(a, &.{
                .{ .bytes = &.{ 0, 0, 0, 0 }, .alignment = 4 },
                .{ .bytes = &.{ 1, 0, 0, 0 }, .alignment = 4 },
            });
        } else {
            try m.placeThreads(a, &.{.{ .bytes = &.{ 1, 0, 0, 0 }, .alignment = 4 }});
        }
        const tls_idx: u32 = if (case.shift) 1 else 0;

        var leaf = try ssa.SsaBuilder.init(a, "leaf", &.{.u64}, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        try leaf.ret(try leaf.add(try leaf.param(0), try leaf.constU64(5)));
        var lf = try leaf.finish();
        lf.attrs.inlining = .never;
        lf.attrs.cold = case.callee_cold;
        const leaf_id = try m.addFunction(a, lf);

        var w = try ssa.SsaBuilder.init(a, "worker", &.{.u64}, .u64);
        defer w.deinit();
        w.switchToBlock(try w.createBlock());
        const p = try w.param(0);
        const q = try w.udiv(p, try w.constU64(7));
        const b0 = try w.load8(try w.strPtr(text, 4), 0);
        const g0 = try w.load64(try w.globalAddr(fixed_g), 0);
        const fptr = try w.reinterpret(try w.fnPtr(leaf_id), .u64);
        const ext = try w.reinterpret(try w.externAddr(sym), .u64);
        const tls = try w.reinterpret(try w.threadAddr(tls_idx), .u64);
        const c = try w.call(leaf_id, .u64, &.{q});
        var sum = try w.add(c, b0);
        sum = try w.add(sum, g0);
        sum = try w.add(sum, fptr);
        sum = try w.add(sum, ext);
        try w.ret(try w.add(sum, tls));
        const worker_id = try m.addFunction(a, try w.finish());

        // An unreachable function with a division must be pruned before final_each.
        var dead = try ssa.SsaBuilder.init(a, "dead", &.{.u64}, .u64);
        defer dead.deinit();
        dead.switchToBlock(try dead.createBlock());
        try dead.ret(try dead.udiv(try dead.param(0), try dead.constU64(3)));
        _ = try m.addFunction(a, try dead.finish());

        m.entries = &.{worker_id};
        session.hits = 0;
        const actual = try optimizeCached(a, t.allocator, &m, .speed, executable.host_vectors, &session, false);
        const expected = try optimized(a, t.allocator, &m, .speed);
        try t.expectEqual(expected.functions.items.len, actual.functions.items.len);
        for (expected.functions.items, actual.functions.items) |*x, *y| {
            try t.expectEqual(digest.of(x), digest.of(y));
        }
        try t.expectEqual(case.expect_hits, session.hits);
        // Verify udiv in worker was strength-reduced in final_each and restored identically.
        try t.expect(mem.findScalar(ssa.Op, actual.functions.items[worker_id].insts.items(.op), .umulh) != null);
    }
}

test "rust.mono opt-1 stores 0-byte sentinel for unchanged functions without mutating borrowed input" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);

    var m: ssa.Module = .{};
    // Already-optimal leaf (`ret (add param0 5)`): `pipeline.optimize` leaves it unchanged -> 0-byte sentinel.
    var leaf = try ssa.SsaBuilder.init(a, "unchanged_leaf", &.{.u64}, .u64);
    defer leaf.deinit();
    leaf.switchToBlock(try leaf.createBlock());
    try leaf.ret(try leaf.add(try leaf.param(0), try leaf.constU64(5)));
    var lf = try leaf.finish();
    lf.attrs.inlining = .never;
    const leaf_id = try m.addFunction(a, lf);

    var entry = try ssa.SsaBuilder.init(a, "entry", &.{.u64}, .u64);
    defer entry.deinit();
    entry.switchToBlock(try entry.createBlock());
    try entry.ret(try entry.call(leaf_id, .u64, &.{try entry.param(0)}));
    const entry_id = try m.addFunction(a, try entry.finish());
    m.entries = &.{entry_id};

    const leaf_before = ssa.digest.of(&m.functions.items[leaf_id]);
    const expected = try optimized(a, t.allocator, &m, .speed);

    // Cold run populates opt-1 with 0-byte sentinel rows for unchanged functions.
    {
        var session: Session = .{
            .home = home,
            .io = t.io,
            .target = "x86_64_linux",
            .cpu = .{},
            .options = .{ .name = "opt-unchanged-sentinel", .goal = .speed },
        };
        defer session.deinit();
        const actual = try optimizeCached(a, t.allocator, &m, .speed, executable.host_vectors, &session, false);
        try t.expectEqual(@as(usize, 0), session.hits);
        var sentinel_rows: usize = 0;
        var it = session.pending.valueIterator();
        while (it.next()) |bytes| {
            if (bytes.len == 0) {
                sentinel_rows += 1;
            }
        }
        try t.expect(sentinel_rows >= 1);
        for (expected.functions.items, actual.functions.items) |*x, *y| {
            try t.expectEqual(ssa.digest.of(x), ssa.digest.of(y));
        }
    }

    // Warm run hits the 0-byte sentinel, yields bit-identical output, and leaves borrowed input untouched.
    {
        var session: Session = .{
            .home = home,
            .io = t.io,
            .target = "x86_64_linux",
            .cpu = .{},
            .use_cross_round = false,
            .options = .{ .name = "opt-unchanged-sentinel", .goal = .speed },
        };
        defer session.deinit();
        const actual = try optimizeCached(a, t.allocator, &m, .speed, executable.host_vectors, &session, false);
        try t.expect(session.hits >= 2);
        try t.expectEqual(leaf_before, ssa.digest.of(&m.functions.items[leaf_id]));
        for (expected.functions.items, actual.functions.items) |*x, *y| {
            try t.expectEqual(ssa.digest.of(x), ssa.digest.of(y));
        }
    }

    // Editing the leaf invalidates its sentinel row cleanly.
    var edited = try ssa.SsaBuilder.init(a, "unchanged_leaf", &.{.u64}, .u64);
    defer edited.deinit();
    edited.switchToBlock(try edited.createBlock());
    try edited.ret(try edited.add(try edited.param(0), try edited.constU64(9)));
    var ef = try edited.finish();
    ef.attrs.inlining = .never;
    m.functions.items[leaf_id] = ef;
    const expected_edited = try optimized(a, t.allocator, &m, .speed);
    {
        var session: Session = .{
            .home = home,
            .io = t.io,
            .target = "x86_64_linux",
            .cpu = .{},
            .options = .{ .name = "opt-unchanged-sentinel", .goal = .speed },
        };
        defer session.deinit();
        const actual = try optimizeCached(a, t.allocator, &m, .speed, executable.host_vectors, &session, false);
        for (expected_edited.functions.items, actual.functions.items) |*x, *y| {
            try t.expectEqual(ssa.digest.of(x), ssa.digest.of(y));
        }
    }
}

test "rust.mono native cache survives shifts of fn_ptr, str_ptr, global_addr, extern_addr and thread_addr" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]executable.Target{ .x86_64_linux, .aarch64_macos }) |target| {
        for ([_]bool{ false, true }) |shift| {
            var m: ssa.Module = .{};
            if (shift) {
                _ = try m.addAlignedRodata(a, "shifted_prefix", 1);
                _ = try m.addGlobal(a, &@as([16]u8, @splat(0)), 8);
                _ = try m.internExternSym(a, "pad_import");
                var pad = try ssa.SsaBuilder.init(a, "pad", &.{}, .u64);
                defer pad.deinit();
                pad.switchToBlock(try pad.createBlock());
                try pad.ret(try pad.constU64(123));
                _ = try m.addFunction(a, try pad.finish());
            }
            const text = try m.addAlignedRodata(a, "hello", 1);
            const glob = try m.addGlobal(a, &.{ 5, 0, 0, 0, 0, 0, 0, 0 }, 8);
            const sym = try m.internExternSym(a, "getpid");
            if (shift) {
                try m.placeThreads(a, &.{
                    .{ .bytes = &.{ 0, 0, 0, 0 }, .alignment = 4 },
                    .{ .bytes = &.{ 7, 0, 0, 0 }, .alignment = 4 },
                });
            } else {
                try m.placeThreads(a, &.{.{ .bytes = &.{ 7, 0, 0, 0 }, .alignment = 4 }});
            }
            var leaf = try ssa.SsaBuilder.init(a, "leaf", &.{}, .u64);
            defer leaf.deinit();
            leaf.switchToBlock(try leaf.createBlock());
            try leaf.ret(try leaf.constU64(42));
            const leaf_id = try m.addFunction(a, try leaf.finish());

            var main_b = try ssa.SsaBuilder.init(a, "main", &.{}, .u64);
            defer main_b.deinit();
            main_b.switchToBlock(try main_b.createBlock());
            var sum = try main_b.call(leaf_id, .u64, &.{});
            sum = try main_b.add(sum, try main_b.reinterpret(try main_b.fnPtr(leaf_id), .u64));
            sum = try main_b.add(sum, try main_b.reinterpret(try main_b.strPtr(text, 5), .u64));
            sum = try main_b.add(sum, try main_b.reinterpret(try main_b.globalAddr(glob), .u64));
            sum = try main_b.add(sum, try main_b.reinterpret(try main_b.externAddr(sym), .u64));
            sum = try main_b.add(sum, try main_b.reinterpret(try main_b.threadAddr(if (shift) 1 else 0), .u64));
            try main_b.ret(sum);
            const main_id = try m.addFunction(a, try main_b.finish());

            var hits: usize = 0;
            const opts: saved.Options = .{ .name = "native-shifts", .goal = .build };
            const cached = try build(a, t.io, home, target, &m, &hits, opts);
            const fresh = try emit(a, target, &m, .build);
            try t.expectEqualSlices(u8, try fresh.link(a, main_id, "main"), try cached.link(a, main_id, "main"));
            // On the shifted build both `leaf` and `main` must hit (only `pad` is new).
            try t.expectEqual(@as(usize, if (shift) 2 else 0), hits);
        }
    }
}

test "explain preserves executable bytes for every goal and selects symbols" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "step", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    const x = try b.param(0);
    const c = try b.add(try b.constU64(3), try b.constU64(5));
    try b.ret(try b.mul(x, c));
    _ = try m.addFunction(a, try b.finish());
    var hits: usize = 0;
    for ([_]Goal{ .build, .size, .speed }) |goal| {
        const opts: saved.Options = .{ .goal = goal, .name = "step" };
        const plain = try build(a, t.io, null, .aarch64_macos, &m, &hits, opts);
        var log = Explanation{ .symbols = &.{"step"}, .filter = "tep" };
        const traced = try buildExplained(a, t.io, null, .aarch64_macos, &m, &hits, opts, &log);
        try t.expectEqualSlices(u8, try plain.link(a, 0, "step"), try traced.link(a, 0, "step"));
        const row = try json.parseFromSliceLeaky(json.Value, a, log.functions(), .{});
        try t.expectEqualStrings("step", row.object.get("function").?.string);
        try @import("../ir/explain_test.zig").check(a, log.functions(), goal != .build);
        log.filter = "absent";
        _ = try buildExplained(a, t.io, null, .aarch64_macos, &m, &hits, opts, &log);
        try t.expectEqual(0, log.functions().len);
    }
}

test "explain filtered caller includes the leaf before inlining and follows joins" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "twice", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    try b.ret(try b.add(p, p));
    var leaf = try b.finish();
    leaf.attrs.inlining = .hint;
    _ = try m.addFunction(a, leaf);
    var caller = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
    caller.switchToBlock(try caller.createBlock());
    const next = try caller.createBlock();
    const v = try caller.call(0, .u64, &.{try caller.param(0)});
    try caller.jump(next);
    caller.switchToBlock(next);
    try caller.ret(v);
    _ = try m.addFunction(a, try caller.finish());
    var hits: usize = 0;
    for (executable.Target.systems) |target| {
        const opts: saved.Options = .{ .name = "caller", .goal = .size };
        var log = Explanation{ .entry = 1, .symbols = &.{ "twice", "caller" }, .filter = "caller" };
        const plain = try build(a, t.io, null, target, &m, &hits, opts);
        const traced = try buildExplained(a, t.io, null, target, &m, &hits, opts, &log);
        try t.expectEqualSlices(u8, try plain.link(a, 1, "caller"), try traced.link(a, 1, "caller"));
        const row = try json.parseFromSliceLeaky(json.Value, a, log.functions(), .{});
        try t.expectEqual(1, row.object.get("inlines").?.array.items.len);
        try t.expect(row.object.get("words").?.array.items.len != 0);
        if (target == .aarch64_macos) try @import("../ir/explain_test.zig").check(a, log.functions(), false);
    }
}

test "explain unwind removal includes a call-free entry graph under filtering" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "leaf", &.{}, .u64);
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.constU64(5));
    _ = try m.addFunction(a, try b.finish());
    var caller = try ssa.SsaBuilder.init(a, "caller", &.{}, .u64);
    caller.switchToBlock(try caller.createBlock());
    const normal = try caller.createBlock();
    const pad = try caller.createBlock();
    const result = try caller.call(0, .u64, &.{});
    try caller.unwind(normal, pad);
    caller.switchToBlock(normal);
    try caller.ret(result);
    caller.switchToBlock(pad);
    _ = try caller.caught(.cleanup);
    try caller.trap();
    _ = try m.addFunction(a, try caller.finish());
    var hits: usize = 0;
    var log = Explanation{ .entry = 1, .symbols = &.{ "leaf", "caller" }, .filter = "caller" };
    _ = try buildExplained(a, t.io, null, .aarch64_macos, &m, &hits, .{ .name = "caller", .goal = .speed }, &log);
    const row = try json.parseFromSliceLeaky(json.Value, a, log.functions(), .{});
    try @import("../ir/explain_test.zig").checkUnwind(row);
}

test "explain includes vector stack homes in the allocation input" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "vector", &.{.ptr}, .u64);
    b.switchToBlock(try b.createBlock());
    const ptr = try b.param(0);
    const v = try b.load128(.u8x16, ptr, 0);
    try b.store128(ptr, try b.v128(.vxor128, v, v), 0);
    try b.ret(try b.load64(ptr, 0));
    _ = try m.addFunction(a, try b.finish());
    var hits: usize = 0;
    for (executable.Target.systems) |target| {
        var log = Explanation{ .symbols = &.{"vector"} };
        _ = try buildExplained(a, t.io, null, target, &m, &hits, .{ .name = "vector", .goal = .build }, &log);
        const row = try json.parseFromSliceLeaky(json.Value, a, log.functions(), .{});
        try t.expect(row.object.contains("lowered"));
        try t.expect(row.object.get("homes").?.object.get("ranges").?.array.items.len != 0);
    }
}

test "explain distinguishes a mask proved by the table from a bound" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "mask", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    const byte = try b.bitAnd(try b.param(0), try b.constU64(255));
    const word = try b.bitAnd(byte, try b.constU64(65535));
    try b.ret(try b.bitAnd(try b.mul(word, try b.constU64(3)), try b.constU64(65535)));
    _ = try m.addFunction(a, try b.finish());
    var hits: usize = 0;
    var log = Explanation{ .symbols = &.{"mask"} };
    _ = try buildExplained(a, t.io, null, .aarch64_macos, &m, &hits, .{ .name = "mask", .goal = .size }, &log);
    try t.expect(mem.find(u8, log.bytes, "(bit_and (bit_and x A) B)") != null);
    try t.expect(mem.find(u8, log.bytes, "[\"unknown\",\"scalar\"]") != null);
}

test "explain keeps promotion across a join separate from scalar equalities" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "join", &.{ .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const other = try b.createBlock();
    const join = try b.createBlock();
    b.switchToBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    const p = try b.stackAlloc(8, 8);
    try b.store64(p, x, 0);
    try b.branch(try b.cmp(.cmp_ult, x, y), other, join);
    b.switchToBlock(other);
    try b.store64(p, y, 0);
    try b.jump(join);
    b.switchToBlock(join);
    try b.ret(try b.load64(p, 0));
    _ = try m.addFunction(a, try b.finish());
    var hits: usize = 0;
    var log = Explanation{ .symbols = &.{"join"} };
    const opts: saved.Options = .{ .goal = .speed, .name = "join" };
    const plain = try build(a, t.io, null, .aarch64_macos, &m, &hits, opts);
    const traced = try buildExplained(a, t.io, null, .aarch64_macos, &m, &hits, opts, &log);
    try t.expectEqualSlices(u8, try plain.link(a, 0, "join"), try traced.link(a, 0, "join"));
    try t.expect(mem.find(u8, log.bytes, "[\"unknown\",\"mem2reg\"]") != null);
}

test "explain starts with the module even when no function matches" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "start", &.{}, .u64);
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.constU64(0));
    _ = try m.addFunction(a, try b.finish());
    var hits: usize = 0;
    var log = Explanation{ .symbols = &.{"start"}, .filter = "absent" };
    _ = try buildExplained(a, t.io, null, .aarch64_linux, &m, &hits, .{ .name = "start" }, &log);
    try t.expect(mem.startsWith(u8, log.bytes, "{\"version\":2,\"revision\":"));
}

test "explain replays every data byte and relocation into Mach-O and Arm ELF" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    const text = try m.addAlignedRodata(a, "a\x00\xffz", 1);
    const table = try m.addVtable(a, &@as([16]u8, @splat(0)), &.{0});
    const at = try m.addGlobal(a, &@as([40]u8, @splat(0)), 8);
    const counter = try m.addGlobal(a, &.{ 3, 5, 0, 0, 0, 0, 0, 0 }, 16);
    const sym = try m.internExternSym(a, "getpid?");
    mem.writeInt(u64, m.globals.items[at + 24 ..][0..8], 2, .little);
    try m.addDataPointer(a, .{ .at = at, .target = .{ .function = 0 } });
    try m.addDataPointer(a, .{ .at = at + 8, .target = .{ .function = 1 } });
    try m.addDataPointer(a, .{ .at = at + 16, .target = .{ .global = counter } });
    try m.addDataPointer(a, .{ .at = at + 24, .target = .{ .rodata = text + 2 } });
    try m.addDataPointer(a, .{ .at = at + 32, .target = .{ .external = .{ .sym = sym } } });
    try m.placeThreads(a, &.{ .{ .bytes = &.{ 0, 0, 0, 0 }, .alignment = 4 }, .{ .bytes = &.{7}, .alignment = 1 } });
    for ([_][]const u8{ "zero", "one" }, 0..) |name, i| {
        var leaf = try ssa.SsaBuilder.init(a, name, &.{}, .u64);
        leaf.switchToBlock(try leaf.createBlock());
        try leaf.ret(try leaf.constU64(i));
        _ = try m.addFunction(a, try leaf.finish());
    }
    var b = try ssa.SsaBuilder.init(a, "start", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    const pid = try b.callIndirect(try b.externAddr(sym), .u64, &.{});
    const index = try b.bitAnd(pid, try b.constU64(1));
    const ptr = try b.add(try b.globalAddr(at), try b.mul(index, try b.constU64(8)));
    _ = try b.callIndirect(try b.load64(ptr, 0), .u64, &.{});
    const slot = try b.add(try b.strPtr(table, 20), try b.constU64(16));
    const shift = try b.constU64(32);
    const delta = try b.asr(try b.shl(try b.load32(slot, 0), shift), shift);
    _ = try b.callIndirect(try b.add(slot, delta), .u64, &.{});
    try b.ret(try b.callIndirect(try b.param(0), .u64, &.{}));
    const entry = try m.addFunction(a, try b.finish());
    var log: Explanation = .{ .entry = entry, .symbols = &.{ "zero", "one", "start" }, .spans = &.{
        .{ .at = text, .len = 4, .global = false, .kind = .data },
        .{ .at = table, .len = 20, .alignment = 8, .global = false, .kind = .data },
        .{ .at = at, .len = 40, .alignment = 8, .global = true, .kind = .data, .def = "TABLE" },
        .{ .at = counter, .len = 8, .alignment = 16, .global = true, .kind = .shared, .def = "COUNT" },
        .{ .at = m.threads.at, .len = 1, .global = true, .kind = .thread, .def = "LOCAL" },
        .{ .at = m.threads.at + 8, .len = 4, .global = true, .kind = .thread, .def = "ZERO", .alignment = 4 },
    } };
    for ([_]executable.Target{ .aarch64_macos, .aarch64_linux }) |target| {
        var hits: usize = 0;
        const image = try buildExplained(a, t.io, null, target, &m, &hits, .{ .name = "start" }, &log);
        const file = try image.link(a, entry, "start");
        try replay(a, target, &m, log.bytes, file);
        var wrong = m;
        wrong.globals = .fromOwnedSlice(try a.dupe(u8, m.globals.items));
        wrong.globals.items[counter] ^= 1;
        switch (image) {
            .wasm32 => unreachable,
            inline else => |machine| try t.expectError(
                error.GlobalLayoutMismatch,
                @import("explain_module.zig").check(a, &wrong, machine),
            ),
        }
    }
}

// Keep only the function bodies. Reconstruct the linker input independently
// from JSON, then require the entire executable, including fixups, to match.
fn replay(a: A, target: executable.Target, input: *const ssa.Module, bytes: []const u8, file: []const u8) !void {
    const t = std.testing;
    const V = json.Value;
    const S = []const u8;
    var m: ssa.Module = .{ .functions = input.functions };
    var offsets: std.ArrayList(struct { at: u32, global: bool }) = .empty;
    var rows: std.ArrayList(V) = .empty;
    var entry: ?u32 = null;
    var lines = mem.tokenizeScalar(u8, bytes, '\n');
    const top = (try json.parseFromSliceLeaky(V, a, lines.next().?, .{})).object;
    try t.expectEqualStrings(target.triple(), top.get("target").?.string);
    try t.expectEqual(64, top.get("revision").?.string.len);
    m.threads = try json.parseFromValueLeaky(ssa.Threads, a, top.get("threads").?, .{});
    var calls: usize = 0;
    while (lines.next()) |line| {
        const row = try json.parseFromSliceLeaky(V, a, line, .{});
        const o = row.object;
        if (o.contains("function")) break;
        if (o.get("entry")) |id| {
            entry = @intCast(id.integer);
            try t.expectEqualStrings(
                if (target == .aarch64_macos) "LC_MAIN" else "__libc_start_main",
                o.get("startup").?.string,
            );
        } else if (o.get("import")) |id| {
            try t.expect(o.get("weak").?.bool);
            if (target == .aarch64_macos) {
                try t.expectEqualStrings(@import("macho_layout.zig").LIBSYSTEM_PATH, o.get("library").?.string);
            }
            try t.expectEqual(1, o.get("signatures").?.array.items.len);
            try t.expectEqual(
                id.integer,
                try m.internExternSym(a, try std.fmt.allocPrint(a, "{s}?", .{o.get("name").?.string})),
            );
        } else if (o.contains("indirect")) {
            const list = o.get("targets").?.array.items;
            try t.expectEqual(([_]usize{ 1, 2, 1, 0 })[calls], list.len);
            try t.expectEqual(calls == 3, o.get("unknown").?.bool);
            for (list, 0..) |v, i| {
                try t.expectEqual(i, @as(usize, @intCast(v.object.get("id").?.integer)));
                try t.expectEqualStrings(if (calls == 0) "import" else "function", v.object.get("target").?.string);
                try t.expectEqualStrings("u64", v.object.get("signature").?.object.get("result").?.string);
            }
            calls += 1;
        } else {
            try t.expectEqual(rows.items.len, @as(usize, @intCast(o.get("global").?.integer)));
            const global = mem.eql(u8, o.get("section").?.string, "globals");
            const list = if (global) &m.globals else &m.rodata;
            const alignment = if (global) &m.globals_alignment else &m.rodata_alignment;
            const at: u32 = @intCast(o.get("at").?.integer);
            const size: u32 = @intCast(o.get("size").?.integer);
            const hex = o.get("bytes").?.string;
            const init = hex.len / 2;
            try t.expectEqual(size, init + @as(usize, @intCast(o.get("zeros").?.integer)));
            try t.expectEqual(list.items.len, at);
            try t.expectEqual(global and at >= m.threads.at, o.get("tls").?.bool);
            if (mem.eql(u8, o.get("name").?.string, "COUNT")) try t.expect(o.get("writable").?.bool);
            alignment.* = @max(alignment.*, @as(u32, @intCast(o.get("alignment").?.integer)));
            try list.appendNTimes(a, 0, size);
            _ = try std.fmt.hexToBytes(list.items[at..][0..init], hex);
            try offsets.append(a, .{ .at = at, .global = global });
            try rows.append(a, row);
        }
    }
    try t.expectEqual(4, calls);
    m.globals.items.len = @intCast(top.get("globals_size").?.integer);
    try t.expectEqual(m.rodata.items.len, @as(usize, @intCast(top.get("rodata_size").?.integer)));
    try t.expectEqual(m.globals_alignment, top.get("globals_alignment").?.integer);
    try t.expectEqual(m.rodata_alignment, top.get("rodata_alignment").?.integer);
    try t.expectEqualSlices(u8, input.globals.items, m.globals.items);
    try t.expectEqualSlices(u8, input.rodata.items, m.rodata.items);
    for (offsets.items, rows.items) |from, row| {
        for (row.object.get("relocations").?.array.items) |v| {
            const r = try json.parseFromValueLeaky(
                struct {
                    offset: u32,
                    target: enum { function, global, import },
                    id: u32,
                    addend: i32,
                    width: u32,
                    kind: S,
                },
                a,
                v,
                .{},
            );
            const at = from.at + r.offset;
            if (!from.global) {
                try t.expectEqualStrings("pc32", r.kind);
                try t.expectEqual(4, r.width);
                try m.vtable_entries.append(a, .{ .rodata_offset = at, .callee = r.id });
                continue;
            }
            try t.expectEqual(8, r.width);
            try m.addDataPointer(a, .{ .at = at, .target = switch (r.target) {
                .function => .{ .function = r.id },
                .import => .{ .external = .{ .sym = r.id, .distance = r.addend } },
                .global => blk: {
                    const to = offsets.items[r.id];
                    const addr = to.at + @as(u32, @intCast(r.addend));
                    break :blk if (to.global) .{ .global = addr } else .{ .rodata = addr };
                },
            } });
        }
    }
    const image = try emit(a, target, &m, .build);
    try t.expectEqualSlices(u8, file, try image.link(a, entry.?, "start"));
}

test "codegen.native lowered loops and splits rebind str_ptr, global_addr, fn_ptr, and call across targets" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);

    // Build a module with a rotatable counted loop that references rodata, globals, fn_ptr, and a direct call,
    // then shift rodata and global offsets on the second build to prove 100% native cache hits and exact rebind.
    for ([_]executable.Target{ .x86_64_linux, .aarch64_macos }) |target| {
        const opts: saved.Options = .{ .name = @tagName(target), .goal = .speed };
        for ([_]u32{ 0, 1 }) |shift| {
            var m: ssa.Module = .{};
            if (shift != 0) {
                _ = try m.addRodata(a, "leading_padding_bytes_to_shift_rodata!");
                try m.globals.appendNTimes(a, 0xaa, 16);
            }
            const s_off = try m.addRodata(a, "abcdefgh");
            const g_off: u32 = @intCast(m.globals.items.len);
            try m.globals.appendNTimes(a, 0, 8);
            mem.writeInt(u64, m.globals.items[g_off..][0..8], 0x12345678, .little);

            // fn 0: leaf helper (never inline so call stays direct)
            var helper = try ssa.SsaBuilder.init(a, "helper", &.{.u64}, .u64);
            defer helper.deinit();
            helper.switchToBlock(try helper.createBlock());
            try helper.ret(try helper.add(try helper.param(0), try helper.constU64(3)));
            var hf = try helper.finish();
            hf.attrs.inlining = .never;
            const helper_id = try m.addFunction(a, hf);

            // fn 1: counted loop referencing str_ptr, global_addr, fn_ptr, and call(helper)
            var main_b = try ssa.SsaBuilder.init(a, "loop_refs", &.{.u64}, .u64);
            defer main_b.deinit();
            const entry = try main_b.createBlock();
            const hdr = try main_b.createBlock();
            const body = try main_b.createBlock();
            const exit = try main_b.createBlock();
            main_b.switchToBlock(entry);
            const n = try main_b.param(0);
            try main_b.writeVar(0, entry, try main_b.constU64(0));
            try main_b.writeVar(1, entry, try main_b.constU64(0));
            try main_b.jump(hdr);
            main_b.switchToBlock(hdr);
            const idx = try main_b.readVar(0, hdr);
            const acc = try main_b.readVar(1, hdr);
            try main_b.branch(try main_b.cmp(.cmp_ult, idx, n), body, exit);
            main_b.switchToBlock(body);
            const sp = try main_b.strPtr(s_off, 8);
            const b0 = try main_b.load8(sp, 0);
            const gp = try main_b.globalAddr(g_off);
            const gv = try main_b.load64(gp, 0);
            const fp = try main_b.fnPtr(helper_id);
            const fp_u = try main_b.reinterpret(fp, .u64);
            const called = try main_b.call(helper_id, .u64, &.{idx});
            const sum1 = try main_b.add(acc, b0);
            const sum2 = try main_b.add(sum1, gv);
            const sum3 = try main_b.add(sum2, fp_u);
            const sum4 = try main_b.add(sum3, called);
            try main_b.writeVar(0, body, try main_b.add(idx, try main_b.constU64(1)));
            try main_b.writeVar(1, body, sum4);
            try main_b.jump(hdr);
            main_b.switchToBlock(exit);
            try main_b.ret(acc);
            const main_id = try m.addFunction(a, try main_b.finish());
            m.entries = try a.dupe(ssa.FnId, &.{main_id});

            var hits: usize = 0;
            const cached = try build(a, t.io, home, target, &m, &hits, opts);
            const fresh = try emit(a, target, &m, .speed);
            if (shift != 0) try t.expectEqual(@as(usize, 2), hits);
            try t.expectEqualSlices(u8, try fresh.link(a, main_id, "m"), try cached.link(a, main_id, "m"));
        }
    }
}

test "codegen.native build mode defers stack coloring behind native-1, tracks extern library changes, and converges across branches" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);

    const buildModule = struct {
        fn run(
            al: A,
            edited_val: u64,
            ext_name: []const u8,
            shift_externs: bool,
        ) !struct { m: ssa.Module, entry: ssa.FnId } {
            var m: ssa.Module = .{};
            if (shift_externs) _ = try m.internExternSym(al, "pad_import");
            const ext_sym = try m.internExternSym(al, ext_name);

            // fn 0: sequential stack slots passed to an indirect extern call (`memset` vs unknown capture).
            var stack_b = try ssa.SsaBuilder.init(al, "stack_user", &.{.u64}, .u64);
            defer stack_b.deinit();
            stack_b.switchToBlock(try stack_b.createBlock());
            const seed = try stack_b.param(0);
            const ext_fn = try stack_b.externAddr(ext_sym);
            const s0 = try stack_b.stackAlloc(4096, 8);
            _ = try stack_b.callIndirect(ext_fn, .ptr, &.{ s0, seed, try stack_b.constU64(4096) });
            const v0 = try stack_b.load64(s0, 0);
            const s1 = try stack_b.stackAlloc(4096, 8);
            _ = try stack_b.callIndirect(ext_fn, .ptr, &.{ s1, v0, try stack_b.constU64(4096) });
            const v1 = try stack_b.load64(s1, 0);
            try stack_b.ret(try stack_b.add(v0, v1));
            const stack_id = try m.addFunction(al, try stack_b.finish());

            // fn 1: editable leaf function.
            var leaf_b = try ssa.SsaBuilder.init(al, "editable", &.{.u64}, .u64);
            defer leaf_b.deinit();
            leaf_b.switchToBlock(try leaf_b.createBlock());
            try leaf_b.ret(try leaf_b.add(try leaf_b.param(0), try leaf_b.constU64(edited_val)));
            const leaf_id = try m.addFunction(al, try leaf_b.finish());

            // fn 2..19: unchanged functions with sequential stack slots (colored lazily on miss only).
            var last_id: ssa.FnId = leaf_id;
            for (0..18) |k| {
                var f_b = try ssa.SsaBuilder.init(al, "unchanged", &.{.u64}, .u64);
                defer f_b.deinit();
                f_b.switchToBlock(try f_b.createBlock());
                const x = try f_b.param(0);
                const a_slot = try f_b.stackAlloc(2048, 8);
                try f_b.store64(a_slot, x, 0);
                const a_val = try f_b.load64(a_slot, 0);
                const b_slot = try f_b.stackAlloc(2048, 8);
                try f_b.store64(b_slot, try f_b.add(a_val, try f_b.constU64(k + 1)), 0);
                const b_val = try f_b.load64(b_slot, 0);
                const prev = try f_b.call(last_id, .u64, &.{b_val});
                try f_b.ret(try f_b.add(prev, b_val));
                last_id = try m.addFunction(al, try f_b.finish());
            }

            // Entry calling both `stack_user` and the chain.
            var main_b = try ssa.SsaBuilder.init(al, "main", &.{.u64}, .u64);
            defer main_b.deinit();
            main_b.switchToBlock(try main_b.createBlock());
            const p = try main_b.param(0);
            const r0 = try main_b.call(stack_id, .u64, &.{p});
            const r1 = try main_b.call(last_id, .u64, &.{p});
            try main_b.ret(try main_b.add(r0, r1));
            const entry = try m.addFunction(al, try main_b.finish());
            m.entries = try al.dupe(ssa.FnId, &.{entry});
            return .{ .m = m, .entry = entry };
        }
    }.run;

    for ([_]executable.Target{ .x86_64_linux, .aarch64_macos }) |target| {
        const opts: saved.Options = .{ .name = @tagName(target), .goal = .build };
        // Cold build with `memset` (C-library -> stack slots coalesce into ~4 KiB frame).
        const m_a = try buildModule(a, 10, "memset", false);
        var hits: usize = 0;
        const img_a = try build(a, t.io, home, target, &m_a.m, &hits, opts);
        try t.expectEqual(@as(usize, 0), hits);
        const fresh_a = try emit(a, target, &m_a.m, .build);
        try t.expectEqualSlices(u8, try fresh_a.link(a, m_a.entry, "m"), try img_a.link(a, m_a.entry, "m"));
        const memset_frame = switch (img_a) {
            .x86_64_linux => |x| x.fn_frame_sizes.items[0],
            .aarch64_macos => |x| x.fn_frame_sizes.items[0],
            else => unreachable,
        };
        try t.expect(memset_frame < 6144);

        // Shifting extern_syms index while keeping `"memset"` must hit 100% of functions.
        const m_shift = try buildModule(a, 10, "memset", true);
        const img_shift = try build(a, t.io, home, target, &m_shift.m, &hits, opts);
        try t.expectEqual(m_shift.m.functions.items.len, hits);
        const fresh_shift = try emit(a, target, &m_shift.m, .build);
        try t.expectEqualSlices(
            u8,
            try fresh_shift.link(a, m_shift.entry, "m"),
            try img_shift.link(a, m_shift.entry, "m"),
        );

        // Changing `"memset"` -> `"custom_capture"` must invalidate `stack_user` (slots can no longer coalesce).
        const m_cap = try buildModule(a, 10, "custom_capture", false);
        const img_cap = try build(a, t.io, home, target, &m_cap.m, &hits, opts);
        try t.expect(hits < m_cap.m.functions.items.len);
        const fresh_cap = try emit(a, target, &m_cap.m, .build);
        try t.expectEqualSlices(u8, try fresh_cap.link(a, m_cap.entry, "m"), try img_cap.link(a, m_cap.entry, "m"));
        const capture_frame = switch (img_cap) {
            .x86_64_linux => |x| x.fn_frame_sizes.items[0],
            .aarch64_macos => |x| x.fn_frame_sizes.items[0],
            else => unreachable,
        };
        try t.expect(capture_frame >= 8192);

        // 1-function body edit invalidates only the edited function (and alternating branches converge to 100% hits).
        const m_b = try buildModule(a, 20, "memset", false);
        const img_b = try build(a, t.io, home, target, &m_b.m, &hits, opts);
        try t.expectEqual(m_b.m.functions.items.len - 1, hits);
        const fresh_b = try emit(a, target, &m_b.m, .build);
        try t.expectEqualSlices(u8, try fresh_b.link(a, m_b.entry, "m"), try img_b.link(a, m_b.entry, "m"));

        // Alternating back to Branch A and Branch B hits 100% on both (zero clobbering!).
        _ = try build(a, t.io, home, target, &m_a.m, &hits, opts);
        try t.expectEqual(m_a.m.functions.items.len, hits);
        _ = try build(a, t.io, home, target, &m_b.m, &hits, opts);
        try t.expectEqual(m_b.m.functions.items.len, hits);
    }
}

test "cross-round speed cache restores unchanged functions without opening opt-1 on leaf edits and ID shifts" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const digest = ssa.digest;
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);

    const buildMod = struct {
        fn run(al: A, leaf_delta: u64, shift: bool) !struct { m: ssa.Module, entry: ssa.FnId } {
            var m: ssa.Module = .{};
            if (shift) {
                _ = try m.addAlignedRodata(al, "pad_rodata", 1);
                const pad_g = try m.addGlobal(al, &@as([16]u8, @splat(0)), 8);
                try m.pieces.append(al, .{ .at = pad_g, .len = 16, .alignment = 8, .global = true });
                _ = try m.internExternSym(al, "pad_ext");
                var dead = try ssa.SsaBuilder.init(al, "dead_shift", &.{}, .u64);
                defer dead.deinit();
                dead.switchToBlock(try dead.createBlock());
                try dead.ret(try dead.constU64(0));
                _ = try m.addFunction(al, try dead.finish());
            }
            var helpers: [18]ssa.FnId = undefined;
            for (0..helpers.len) |k| {
                var b = try ssa.SsaBuilder.init(al, "helper", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                const p = try b.param(0);
                const q = try b.udiv(p, try b.constU64(k + 3));
                try b.ret(try b.add(q, try b.constU64(k * 7 + 1)));
                var f = try b.finish();
                f.attrs.inlining = .never;
                helpers[k] = try m.addFunction(al, f);
            }
            var leaf = try ssa.SsaBuilder.init(al, "edited_leaf", &.{.u64}, .u64);
            defer leaf.deinit();
            leaf.switchToBlock(try leaf.createBlock());
            const lp = try leaf.param(0);
            try leaf.ret(try leaf.add(try leaf.udiv(lp, try leaf.constU64(5)), try leaf.constU64(leaf_delta)));
            var lf = try leaf.finish();
            lf.attrs.inlining = .never;
            const leaf_id = try m.addFunction(al, lf);

            var entry_b = try ssa.SsaBuilder.init(al, "entry", &.{.u64}, .u64);
            defer entry_b.deinit();
            entry_b.switchToBlock(try entry_b.createBlock());
            const x = try entry_b.param(0);
            try entry_b.ret(try entry_b.call(leaf_id, .u64, &.{x}));
            const entry = try m.addFunction(al, try entry_b.finish());

            var other_b = try ssa.SsaBuilder.init(al, "other_entry", &.{.u64}, .u64);
            defer other_b.deinit();
            other_b.switchToBlock(try other_b.createBlock());
            const ox = try other_b.param(0);
            var sum = try other_b.constU64(0);
            for (helpers) |hid| {
                sum = try other_b.add(sum, try other_b.call(hid, .u64, &.{ox}));
            }
            try other_b.ret(sum);
            const other_entry = try m.addFunction(al, try other_b.finish());
            m.entries = try al.dupe(ssa.FnId, &.{ entry, other_entry });
            return .{ .m = m, .entry = entry };
        }
    }.run;

    const opts: saved.Options = .{ .name = "xround-leaf", .goal = .speed };
    // 1. Cold run records `.xround` snapshot.
    const cold_mod = try buildMod(a, 11, false);
    {
        var s: Session = .{ .home = home, .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = opts };
        defer s.deinit();
        const actual = try optimizeCached(a, t.allocator, &cold_mod.m, .speed, executable.host_vectors, &s, false);
        try s.finish();
        const expected = try optimized(a, t.allocator, &cold_mod.m, .speed);
        try t.expectEqual(@as(usize, 0), s.cross_round_hits);
        for (expected.functions.items, actual.functions.items) |*x, *y| {
            try t.expectEqual(digest.of(x), digest.of(y));
        }
    }

    // 2. Warm 0-edit + ID shift restores all surviving functions without opening `opt-1`.
    const shift_mod = try buildMod(a, 11, true);
    {
        var s: Session = .{ .home = home, .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = opts };
        defer s.deinit();
        const actual = try optimizeCached(a, t.allocator, &shift_mod.m, .speed, executable.host_vectors, &s, false);
        const expected = try optimized(a, t.allocator, &shift_mod.m, .speed);
        try t.expectEqual(@as(usize, 21), s.cross_round_hits);
        try t.expect(!s.pack_loaded);
        for (expected.functions.items, actual.functions.items) |*x, *y| {
            try t.expectEqual(digest.of(x), digest.of(y));
        }
    }

    // 3. 1-line leaf edit restores all 20 untouched functions (`edited_leaf` is `.never` opaque barrier)
    //    via Tier 2 without opening `opt-1`, bit-identical to cold.
    const edit_mod = try buildMod(a, 29, false);
    {
        var s: Session = .{ .home = home, .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = opts };
        defer s.deinit();
        const actual = try optimizeCached(a, t.allocator, &edit_mod.m, .speed, executable.host_vectors, &s, false);
        const expected = try optimized(a, t.allocator, &edit_mod.m, .speed);
        try t.expectEqual(@as(usize, 20), s.cross_round_hits);
        try t.expect(!s.pack_loaded);
        for (expected.functions.items, actual.functions.items) |*x, *y| {
            try t.expectEqual(digest.of(x), digest.of(y));
        }
    }
    var native_hits: usize = 0;
    const cached_img = try build(a, t.io, home, .x86_64_linux, &edit_mod.m, &native_hits, opts);
    const fresh_img = try emit(a, .x86_64_linux, &edit_mod.m, .speed);
    try t.expectEqualSlices(
        u8,
        try fresh_img.link(a, edit_mod.entry, "m"),
        try cached_img.link(a, edit_mod.entry, "m"),
    );
}

test "cross-round speed cache invalidates on callee edits, site-count flips, internal_abi edits, and depth-2 globals" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const digest = ssa.digest;
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);

    // 1. Site-count `uses == 1` <-> `uses == 2` transitions + callee body edit + internal_abi caller change.
    const buildSiteMod = struct {
        fn run(al: A, b_calls_shared: bool, shared_const: u64, b_abi_arg: ?u64) !struct {
            m: ssa.Module,
            entry: ssa.FnId,
        } {
            var m: ssa.Module = .{};
            // Medium callee: too big for general auto-inlining, eligible when sole caller (`uses == 1`).
            var sh = try ssa.SsaBuilder.init(al, "shared_mid", &.{.u64}, .u64);
            defer sh.deinit();
            sh.switchToBlock(try sh.createBlock());
            var acc = try sh.param(0);
            for (0..45) |k| {
                acc = try sh.udiv(acc, try sh.constU64(3 + (k % 7)));
                acc = try sh.add(acc, try sh.constU64(shared_const + k));
            }
            try sh.ret(acc);
            const shared_id = try m.addFunction(al, try sh.finish());

            // Non-inlined ABI target: constant-param specialization depends on all live callers agreeing.
            var abi_t = try ssa.SsaBuilder.init(al, "abi_target", &.{ .u64, .u64 }, .u64);
            defer abi_t.deinit();
            abi_t.switchToBlock(try abi_t.createBlock());
            const p0 = try abi_t.param(0);
            const p1 = try abi_t.param(1);
            try abi_t.ret(try abi_t.add(try abi_t.mul(p0, try abi_t.constU64(3)), p1));
            var af = try abi_t.finish();
            af.attrs.inlining = .never;
            const abi_id = try m.addFunction(al, af);

            // Caller A always calls `shared_mid` and `abi_target(5, x)`.
            var ca = try ssa.SsaBuilder.init(al, "caller_a", &.{.u64}, .u64);
            defer ca.deinit();
            ca.switchToBlock(try ca.createBlock());
            const xa = try ca.param(0);
            const r1 = try ca.call(shared_id, .u64, &.{xa});
            const r2 = try ca.call(abi_id, .u64, &.{ try ca.constU64(5), xa });
            try ca.ret(try ca.add(r1, r2));
            var caf = try ca.finish();
            caf.attrs.inlining = .never;
            const ca_id = try m.addFunction(al, caf);

            // Caller B optionally calls `shared_mid` and optionally calls `abi_target(b_abi_arg, x)`.
            var cb = try ssa.SsaBuilder.init(al, "caller_b", &.{.u64}, .u64);
            defer cb.deinit();
            cb.switchToBlock(try cb.createBlock());
            const xb = try cb.param(0);
            var sb = xb;
            if (b_calls_shared) sb = try cb.add(sb, try cb.call(shared_id, .u64, &.{xb}));
            if (b_abi_arg) |arg| sb = try cb.add(sb, try cb.call(abi_id, .u64, &.{ try cb.constU64(arg), xb }));
            try cb.ret(sb);
            var cbf = try cb.finish();
            cbf.attrs.inlining = .never;
            const cb_id = try m.addFunction(al, cbf);

            // Unrelated helpers that should stay cached across edits.
            var extras: [10]ssa.FnId = undefined;
            for (0..extras.len) |k| {
                var eb = try ssa.SsaBuilder.init(al, "extra", &.{.u64}, .u64);
                defer eb.deinit();
                eb.switchToBlock(try eb.createBlock());
                try eb.ret(try eb.add(try eb.param(0), try eb.constU64(100 + k)));
                var ef = try eb.finish();
                ef.attrs.inlining = .never;
                extras[k] = try m.addFunction(al, ef);
            }

            var main_b = try ssa.SsaBuilder.init(al, "entry", &.{.u64}, .u64);
            defer main_b.deinit();
            main_b.switchToBlock(try main_b.createBlock());
            const xm = try main_b.param(0);
            var total = try main_b.add(try main_b.call(ca_id, .u64, &.{xm}), try main_b.call(cb_id, .u64, &.{xm}));
            for (extras) |eid| total = try main_b.add(total, try main_b.call(eid, .u64, &.{xm}));
            try main_b.ret(total);
            const entry = try m.addFunction(al, try main_b.finish());
            m.entries = try al.dupe(ssa.FnId, &.{entry});
            return .{ .m = m, .entry = entry };
        }
    }.run;

    const cases = [_]struct { b_shared: bool, sh_c: u64, b_abi: ?u64 }{
        // Cold: sole caller of `shared_mid` (`uses == 1`), sole caller of `abi_target(5, _)`.
        .{ .b_shared = false, .sh_c = 1, .b_abi = null },
        // Add 2nd caller of `shared_mid` (`uses` 1 -> 2) and conflicting caller of `abi_target(7, _)`.
        .{ .b_shared = true, .sh_c = 1, .b_abi = 7 },
        // Edit `shared_mid` body while keeping 2 callers.
        .{ .b_shared = true, .sh_c = 9, .b_abi = 7 },
        // Remove 2nd caller of `shared_mid` (`uses` 2 -> 1) and remove conflicting `abi_target` caller.
        .{ .b_shared = false, .sh_c = 9, .b_abi = null },
    };
    const site_opts: saved.Options = .{ .name = "xround-sites", .goal = .speed };
    for (cases) |c| {
        const built = try buildSiteMod(a, c.b_shared, c.sh_c, c.b_abi);
        var s: Session = .{ .home = home, .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = site_opts };
        defer s.deinit();
        const actual = try optimizeCached(a, t.allocator, &built.m, .speed, executable.host_vectors, &s, false);
        try s.finish();
        const expected = try optimized(a, t.allocator, &built.m, .speed);
        try t.expectEqual(expected.functions.items.len, actual.functions.items.len);
        for (expected.functions.items, actual.functions.items) |*x, *y| {
            try t.expectEqual(digest.of(x), digest.of(y));
        }
    }

    // 2. Depth-2 fixed global (`outer_g -> inner_g -> byte`): both `opt-1` and cross-round hit and invalidate cleanly.
    const buildDepth2 = struct {
        fn run(al: A, inner_val: u8) !ssa.Module {
            var m: ssa.Module = .{};
            const inner_g = try m.addGlobal(al, &.{ inner_val, 0, 0, 0, 0, 0, 0, 0 }, 8);
            try m.pieces.append(al, .{ .at = inner_g, .len = 8, .alignment = 8, .global = true });
            try m.fix(al, inner_g, 8);
            const outer_g = try m.addGlobal(al, &@as([8]u8, @splat(0)), 8);
            try m.pieces.append(al, .{ .at = outer_g, .len = 8, .alignment = 8, .global = true });
            try m.fix(al, outer_g, 8);
            try m.data_pointers.append(al, .{
                .at = outer_g,
                .len = 8,
                .object = inner_g,
                .target = .{ .global = inner_g },
            });

            var f_b = try ssa.SsaBuilder.init(al, "read_depth2", &.{.u64}, .u64);
            defer f_b.deinit();
            f_b.switchToBlock(try f_b.createBlock());
            const p = try f_b.load64(try f_b.globalAddr(outer_g), 0);
            const ptr = try f_b.reinterpret(p, .ptr);
            const v = try f_b.load8(ptr, 0);
            try f_b.ret(try f_b.add(try f_b.param(0), v));
            const fid = try m.addFunction(al, try f_b.finish());
            m.entries = try al.dupe(ssa.FnId, &.{fid});
            return m;
        }
    }.run;

    var mem_files: @import("pack.zig").Files = .{ .a = a };
    const d2_opts: saved.Options = .{ .name = "xround-depth2", .goal = .speed, .files = &mem_files };
    const d2_a = try buildDepth2(a, 42);
    const d2_b = try buildDepth2(a, 99);
    // Cold run populates both `opt-1` (depth-2 fixed global) and `.xround`.
    {
        var s: Session = .{ .home = "/mem", .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = d2_opts };
        defer s.deinit();
        _ = try optimizeCached(a, t.allocator, &d2_a, .speed, executable.host_vectors, &s, false);
        try s.finish();
    }
    // Warm `opt-1` without cross-round must hit on the depth-2 fixed global.
    {
        var s: Session = .{
            .home = "/mem",
            .io = t.io,
            .target = "x86_64_linux",
            .cpu = .{},
            .use_cross_round = false,
            .options = d2_opts,
        };
        defer s.deinit();
        const actual = try optimizeCached(a, t.allocator, &d2_a, .speed, executable.host_vectors, &s, false);
        try t.expect(s.hits >= 1);
        const expected = try optimized(a, t.allocator, &d2_a, .speed);
        try t.expectEqual(digest.of(&expected.functions.items[0]), digest.of(&actual.functions.items[0]));
    }
    // Warm cross-round hit on identical depth-2 global.
    {
        var s: Session = .{ .home = "/mem", .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = d2_opts };
        defer s.deinit();
        const actual = try optimizeCached(a, t.allocator, &d2_a, .speed, executable.host_vectors, &s, false);
        try t.expectEqual(@as(usize, 1), s.cross_round_hits);
        const expected = try optimized(a, t.allocator, &d2_a, .speed);
        try t.expectEqual(digest.of(&expected.functions.items[0]), digest.of(&actual.functions.items[0]));
    }
    // Changing `inner_val` from 42 -> 99 must invalidate and match cold output bit-for-bit.
    {
        var s: Session = .{ .home = "/mem", .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = d2_opts };
        defer s.deinit();
        const actual = try optimizeCached(a, t.allocator, &d2_b, .speed, executable.host_vectors, &s, false);
        const expected = try optimized(a, t.allocator, &d2_b, .speed);
        try t.expectEqual(digest.of(&expected.functions.items[0]), digest.of(&actual.functions.items[0]));
    }
    // Corrupted `.xround` sidecar must fall back cleanly with bit-identical output.
    {
        var it = mem_files.contents.iterator();
        while (it.next()) |entry| {
            if (mem.endsWith(u8, entry.key_ptr.*, ".xround")) {
                const bad = try a.dupe(u8, entry.value_ptr.*);
                bad[bad.len - 1] ^= 0xaa;
                entry.value_ptr.* = bad;
            }
        }
        var s: Session = .{ .home = "/mem", .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = d2_opts };
        defer s.deinit();
        const actual = try optimizeCached(a, t.allocator, &d2_b, .speed, executable.host_vectors, &s, false);
        try t.expectEqual(@as(usize, 0), s.cross_round_hits);
        const expected = try optimized(a, t.allocator, &d2_b, .speed);
        try t.expectEqual(digest.of(&expected.functions.items[0]), digest.of(&actual.functions.items[0]));
    }
}

test "cross-round speed cache handles devirt impl addition, materialized cone retry, and program budget boundary" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const digest = ssa.digest;
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);

    // 1. Devirt impl addition: 1 closed target (devirt promoted) -> add 2nd target -> bit-exact to cold.
    const buildDevirt = struct {
        fn run(al: A, two_targets: bool) !ssa.Module {
            var m: ssa.Module = .{};
            var impl_a = try ssa.SsaBuilder.init(al, "impl_a", &.{.u64}, .u64);
            defer impl_a.deinit();
            impl_a.switchToBlock(try impl_a.createBlock());
            try impl_a.ret(try impl_a.add(try impl_a.param(0), try impl_a.constU64(11)));
            const a_id = try m.addFunction(al, try impl_a.finish());

            var impl_b = try ssa.SsaBuilder.init(al, "impl_b", &.{.u64}, .u64);
            defer impl_b.deinit();
            impl_b.switchToBlock(try impl_b.createBlock());
            try impl_b.ret(try impl_b.add(try impl_b.param(0), try impl_b.constU64(22)));
            const b_id = try m.addFunction(al, try impl_b.finish());

            const vt_a = try m.addAlignedRodata(al, &@as([16]u8, @splat(0)), 8);
            try m.vtable_entries.append(al, .{ .rodata_offset = vt_a + 8, .callee = a_id });
            const vt_b = try m.addAlignedRodata(al, &@as([16]u8, @splat(0)), 8);
            try m.vtable_entries.append(al, .{ .rodata_offset = vt_b + 8, .callee = b_id });

            const targets = if (two_targets)
                try al.dupe(ssa.Devirt.Target, &.{
                    .{
                        .type_digest = 1,
                        .vtable_offset = vt_a + 8,
                        .span_offset = vt_a,
                        .span_len = 16,
                        .callee = a_id,
                        .impl_crate = 0,
                    },
                    .{
                        .type_digest = 2,
                        .vtable_offset = vt_b + 8,
                        .span_offset = vt_b,
                        .span_len = 16,
                        .callee = b_id,
                        .impl_crate = 0,
                    },
                })
            else
                try al.dupe(ssa.Devirt.Target, &.{
                    .{
                        .type_digest = 1,
                        .vtable_offset = vt_a + 8,
                        .span_offset = vt_a,
                        .span_len = 16,
                        .callee = a_id,
                        .impl_crate = 0,
                    },
                });
            m.devirt.targets = targets;
            m.devirt.sites = try al.dupe(ssa.Devirt.Site, &.{.{
                .slot = 0,
                .digest = 0x1234,
                .targets_start = 0,
                .targets_len = @intCast(targets.len),
                .closed = true,
                .slot_offset = 8,
            }});

            var caller = try ssa.SsaBuilder.init(al, "dispatch", &.{ .ptr, .u64 }, .u64);
            defer caller.deinit();
            caller.switchToBlock(try caller.createBlock());
            const vtbl = try caller.param(0);
            const arg = try caller.param(1);
            const slot = try caller.load32(vtbl, 8);
            const fn_ptr = try caller.reinterpret(slot, .ptr);
            const res = try caller.callIndirect(fn_ptr, .u64, &.{arg});
            try caller.ret(res);
            var caller_fn = try caller.finish();
            caller_fn.insts.items(.aux)[slot] = 0;
            const caller_id = try m.addFunction(al, caller_fn);
            m.entries = try al.dupe(ssa.FnId, &.{caller_id});
            return m;
        }
    }.run;

    const devirt_opts: saved.Options = .{ .name = "xround-devirt", .goal = .speed };
    const dv1 = try buildDevirt(a, false);
    const dv2 = try buildDevirt(a, true);
    {
        var s: Session = .{ .home = home, .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = devirt_opts };
        defer s.deinit();
        _ = try optimizeCached(a, t.allocator, &dv1, .speed, executable.host_vectors, &s, false);
        try s.finish();
    }
    {
        var s: Session = .{ .home = home, .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = devirt_opts };
        defer s.deinit();
        const actual = try optimizeCached(a, t.allocator, &dv1, .speed, executable.host_vectors, &s, false);
        try t.expect(s.cross_round_hits >= 1);
        const expected = try optimized(a, t.allocator, &dv1, .speed);
        for (expected.functions.items, actual.functions.items) |*x, *y| {
            try t.expectEqual(digest.of(x), digest.of(y));
        }
    }
    {
        var s: Session = .{ .home = home, .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = devirt_opts };
        defer s.deinit();
        const actual = try optimizeCached(a, t.allocator, &dv2, .speed, executable.host_vectors, &s, false);
        const expected = try optimized(a, t.allocator, &dv2, .speed);
        for (expected.functions.items, actual.functions.items) |*x, *y| {
            try t.expectEqual(digest.of(x), digest.of(y));
        }
    }

    // 2. Materialized direct call via fixed global `DataPointer` (`retry_cone` widens `Cone(Dirty)` and hits Tier 2).
    const buildMat = struct {
        fn run(al: A, dirty_const: u64) !ssa.Module {
            var m: ssa.Module = .{};
            var helper = try ssa.SsaBuilder.init(al, "small_helper", &.{.u64}, .u64);
            defer helper.deinit();
            helper.switchToBlock(try helper.createBlock());
            try helper.ret(try helper.add(try helper.param(0), try helper.constU64(7)));
            const helper_id = try m.addFunction(al, try helper.finish());

            const fn_slot = try m.addGlobal(al, &@as([8]u8, @splat(0)), 8);
            try m.pieces.append(al, .{ .at = fn_slot, .len = 8, .alignment = 8, .global = true });
            try m.fix(al, fn_slot, 8);
            try m.data_pointers.append(al, .{ .at = fn_slot, .len = 8, .target = .{ .function = helper_id } });

            var clean_ids: [16]ssa.FnId = undefined;
            for (0..clean_ids.len) |k| {
                var cb = try ssa.SsaBuilder.init(al, "clean_fn", &.{.u64}, .u64);
                defer cb.deinit();
                cb.switchToBlock(try cb.createBlock());
                const x = try cb.param(0);
                try cb.ret(try cb.add(try cb.udiv(x, try cb.constU64(k + 3)), try cb.constU64(k + 1)));
                var cf = try cb.finish();
                cf.attrs.inlining = .never;
                clean_ids[k] = try m.addFunction(al, cf);
            }

            // Dirty entry loads `helper_id` through fixed global `fn_slot` so round-0 `loads` materializes `.call`.
            var db = try ssa.SsaBuilder.init(al, "dirty_mat", &.{.u64}, .u64);
            defer db.deinit();
            db.switchToBlock(try db.createBlock());
            const dx = try db.param(0);
            const fp = try db.load64(try db.globalAddr(fn_slot), 0);
            const call_res = try db.callIndirect(try db.reinterpret(fp, .ptr), .u64, &.{dx});
            try db.ret(try db.add(call_res, try db.constU64(dirty_const)));
            const dirty_id = try m.addFunction(al, try db.finish());

            var main_b = try ssa.SsaBuilder.init(al, "other_entry", &.{.u64}, .u64);
            defer main_b.deinit();
            main_b.switchToBlock(try main_b.createBlock());
            const mx = try main_b.param(0);
            var sum = try main_b.constU64(0);
            for (clean_ids) |cid| sum = try main_b.add(sum, try main_b.call(cid, .u64, &.{mx}));
            try main_b.ret(sum);
            const other_id = try m.addFunction(al, try main_b.finish());
            m.entries = try al.dupe(ssa.FnId, &.{ dirty_id, other_id });
            return m;
        }
    }.run;

    const mat_opts: saved.Options = .{ .name = "xround-mat", .goal = .speed };
    const mat1 = try buildMat(a, 10);
    const mat2 = try buildMat(a, 20);
    {
        var s: Session = .{ .home = home, .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = mat_opts };
        defer s.deinit();
        _ = try optimizeCached(a, t.allocator, &mat1, .speed, executable.host_vectors, &s, false);
        try s.finish();
    }
    {
        var s: Session = .{ .home = home, .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = mat_opts };
        defer s.deinit();
        const actual = try optimizeCached(a, t.allocator, &mat2, .speed, executable.host_vectors, &s, false);
        try t.expect(s.cross_round_hits >= 16);
        try t.expect(!s.pack_loaded);
        const expected = try optimized(a, t.allocator, &mat2, .speed);
        for (expected.functions.items, actual.functions.items) |*x, *y| {
            try t.expectEqual(digest.of(x), digest.of(y));
        }
    }

    // 3. Global program budget exhaustion boundary: both same-budget and shifted-budget edits stay bit-exact.
    const buildBudget = struct {
        fn run(al: A, leaf_val: u64, extra_ops: usize) !ssa.Module {
            var m: ssa.Module = .{};
            // Inlinable medium callee (~105 insts); 20 callers * 12 calls > 16,384 global budget ceiling.
            var med = try ssa.SsaBuilder.init(al, "med_callee", &.{.u64}, .u64);
            defer med.deinit();
            med.switchToBlock(try med.createBlock());
            var mv = try med.param(0);
            for (0..50) |k| {
                mv = try med.udiv(mv, try med.constU64(3 + (k % 5)));
                mv = try med.add(mv, try med.constU64(k + 1));
            }
            try med.ret(mv);
            const med_id = try m.addFunction(al, try med.finish());

            var callers: [20]ssa.FnId = undefined;
            for (0..callers.len) |k| {
                var cb = try ssa.SsaBuilder.init(al, "budget_caller", &.{.u64}, .u64);
                defer cb.deinit();
                cb.switchToBlock(try cb.createBlock());
                var acc = try cb.param(0);
                for (0..12) |_| acc = try cb.call(med_id, .u64, &.{acc});
                try cb.ret(try cb.add(acc, try cb.constU64(k)));
                var cf = try cb.finish();
                cf.attrs.inlining = .never;
                callers[k] = try m.addFunction(al, cf);
            }

            var leaf = try ssa.SsaBuilder.init(al, "budget_leaf", &.{.u64}, .u64);
            defer leaf.deinit();
            leaf.switchToBlock(try leaf.createBlock());
            var lv = try leaf.add(try leaf.param(0), try leaf.constU64(leaf_val));
            for (0..extra_ops) |k| lv = try leaf.udiv(lv, try leaf.constU64(3 + (k % 5)));
            try leaf.ret(lv);
            var lf = try leaf.finish();
            lf.attrs.inlining = .never;
            const leaf_id = try m.addFunction(al, lf);

            var entries: [21]ssa.FnId = undefined;
            @memcpy(entries[0..20], &callers);
            entries[20] = leaf_id;
            m.entries = try al.dupe(ssa.FnId, &entries);
            return m;
        }
    }.run;

    const bud_opts: saved.Options = .{ .name = "xround-budget", .goal = .speed };
    const bud_cold = try buildBudget(a, 1, 0);
    const bud_same = try buildBudget(a, 2, 0);
    const bud_grow = try buildBudget(a, 2, 400);
    {
        var s: Session = .{ .home = home, .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = bud_opts };
        defer s.deinit();
        _ = try optimizeCached(a, t.allocator, &bud_cold, .speed, executable.host_vectors, &s, false);
        try s.finish();
    }
    for ([_]ssa.Module{ bud_same, bud_grow }) |bm| {
        var s: Session = .{ .home = home, .io = t.io, .target = "x86_64_linux", .cpu = .{}, .options = bud_opts };
        defer s.deinit();
        const actual = try optimizeCached(a, t.allocator, &bm, .speed, executable.host_vectors, &s, false);
        const expected = try optimized(a, t.allocator, &bm, .speed);
        try t.expectEqual(expected.functions.items.len, actual.functions.items.len);
        for (expected.functions.items, actual.functions.items) |*x, *y| {
            try t.expectEqual(digest.of(x), digest.of(y));
        }
    }
}

test "rust.mono sibling targets share opt-1 and native-1 packs via disk and pack shelf while isolating xround" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);

    const buildSibling = struct {
        fn run(al: A, seed: u64, shift: bool) !struct { m: ssa.Module, entry: ssa.FnId } {
            var m: ssa.Module = .{};
            if (shift) {
                var pad = try ssa.SsaBuilder.init(al, "pad_extra", &.{.u64}, .u64);
                defer pad.deinit();
                pad.switchToBlock(try pad.createBlock());
                try pad.ret(try pad.add(try pad.param(0), try pad.constU64(seed + 1)));
                var pf = try pad.finish();
                pf.attrs.inlining = .never;
                _ = try m.addFunction(al, pf);
            }
            var leaf = try ssa.SsaBuilder.init(al, "shared_leaf", &.{.u64}, .u64);
            defer leaf.deinit();
            leaf.switchToBlock(try leaf.createBlock());
            const q = try leaf.udiv(try leaf.param(0), try leaf.constU64(7));
            try leaf.ret(try leaf.add(q, try leaf.constU64(19)));
            var lf = try leaf.finish();
            lf.attrs.inlining = .never;
            const leaf_id = try m.addFunction(al, lf);

            var callers: [6]ssa.FnId = undefined;
            for (0..callers.len) |k| {
                var cb = try ssa.SsaBuilder.init(al, "shared_caller", &.{.u64}, .u64);
                defer cb.deinit();
                cb.switchToBlock(try cb.createBlock());
                const v = try cb.call(leaf_id, .u64, &.{try cb.param(0)});
                try cb.ret(try cb.add(v, try cb.constU64(k + 1)));
                var cf = try cb.finish();
                cf.attrs.inlining = .never;
                callers[k] = try m.addFunction(al, cf);
            }

            var main_b = try ssa.SsaBuilder.init(al, "main_fn", &.{.u64}, .u64);
            defer main_b.deinit();
            main_b.switchToBlock(try main_b.createBlock());
            const p = try main_b.param(0);
            var sum = try main_b.constU64(seed);
            for (callers) |cid| sum = try main_b.add(sum, try main_b.call(cid, .u64, &.{p}));
            try main_b.ret(sum);
            var mf = try main_b.finish();
            mf.attrs.inlining = .never;
            const entry = try m.addFunction(al, mf);
            m.entries = try al.dupe(ssa.FnId, &.{entry});
            return .{ .m = m, .entry = entry };
        }
    }.run;

    const sib_a = try buildSibling(a, 101, false);
    const sib_b = try buildSibling(a, 202, true);
    const opts_a: saved.Options = .{ .name = "demo:src/bin/a.rs:a", .shared_name = "demo:.", .goal = .speed };
    const opts_b: saved.Options = .{ .name = "demo:src/bin/b.rs:b", .shared_name = "demo:.", .goal = .speed };

    // 1. Disk sharing: Target A populates shared `opt-1` and `native-1` plus its own `.xround`.
    var hits_a: usize = 0;
    const img_a = try measured(a, t.io, home, .x86_64_linux, &sib_a.m, &hits_a, opts_a, null);
    try t.expectEqual(@as(usize, 0), hits_a);
    const fresh_a = try emit(a, .x86_64_linux, &sib_a.m, .speed);
    try t.expectEqualSlices(u8, try fresh_a.link(a, sib_a.entry, "a"), try img_a.link(a, sib_a.entry, "a"));

    // Target B (with shifted FnIds and different main) gets `opt-1` and `native-1` hits on the 7 shared functions!
    {
        var s_opt: Session = .{
            .home = home,
            .io = t.io,
            .target = "x86_64_linux",
            .cpu = executable.Target.x86_64_linux.features(),
            .options = opts_b,
        };
        defer s_opt.deinit();
        _ = try optimizeCached(
            a,
            t.allocator,
            &sib_b.m,
            .speed,
            executable.Target.x86_64_linux.vectors(),
            &s_opt,
            false,
        );
        try t.expect(s_opt.hits >= 7);
        try t.expectEqual(@as(usize, 0), s_opt.cross_round_hits);
    }
    var hits_b: usize = 0;
    const img_b = try measured(a, t.io, home, .x86_64_linux, &sib_b.m, &hits_b, opts_b, null);
    try t.expect(hits_b >= 7);
    const fresh_b = try emit(a, .x86_64_linux, &sib_b.m, .speed);
    try t.expectEqualSlices(u8, try fresh_b.link(a, sib_b.entry, "b"), try img_b.link(a, sib_b.entry, "b"));

    // Target A's `.xround` sidecar was NOT clobbered by Target B.
    {
        var s_a2: Session = .{
            .home = home,
            .io = t.io,
            .target = "x86_64_linux",
            .cpu = executable.Target.x86_64_linux.features(),
            .options = opts_a,
        };
        defer s_a2.deinit();
        _ = try optimizeCached(
            a,
            t.allocator,
            &sib_a.m,
            .speed,
            executable.Target.x86_64_linux.vectors(),
            &s_a2,
            false,
        );
        try t.expectEqual(@as(usize, 8), s_a2.cross_round_hits);
        try t.expect(!s_a2.pack_loaded);
    }

    // 2. In-RAM `PackShelf` sharing: delete disk packs after Target 1 and free Target 1's arena;
    // Target 2 still gets both `opt-1` and `native-1` hits from RAM with bit-identical linked output.
    var tmp_shelf = t.tmpDir(.{});
    defer tmp_shelf.cleanup();
    var shelf_arena = heap.ArenaAllocator.init(t.allocator);
    defer shelf_arena.deinit();
    const shelf_home = try tmp_shelf.dir.realPathFileAlloc(t.io, ".", shelf_arena.allocator());
    var pack_shelf: PackShelf = .{ .backing = t.allocator, .a = shelf_arena.allocator() };
    defer pack_shelf.deinit();

    const shelf_opts_a: saved.Options = .{
        .name = "demo:src/bin/a.rs:a",
        .shared_name = "demo:.",
        .goal = .speed,
        .shelf = &pack_shelf,
    };
    const shelf_opts_b: saved.Options = .{
        .name = "demo:src/bin/b.rs:b",
        .shared_name = "demo:.",
        .goal = .speed,
        .shelf = &pack_shelf,
    };

    {
        var arena1 = heap.ArenaAllocator.init(t.allocator);
        defer arena1.deinit();
        const a1 = arena1.allocator();
        const s1 = try buildSibling(a1, 101, false);
        var h1: usize = 0;
        _ = try measured(a1, t.io, shelf_home, .x86_64_linux, &s1.m, &h1, shelf_opts_a, null);
        try t.expectEqual(@as(usize, 0), h1);
    }

    // Wipe the on-disk `.blaze/store` directory completely so Target 2 can only hit via `pack_shelf` in RAM.
    try tmp_shelf.dir.deleteTree(t.io, ".blaze");

    {
        var arena2 = heap.ArenaAllocator.init(t.allocator);
        defer arena2.deinit();
        const a2 = arena2.allocator();
        const s2 = try buildSibling(a2, 202, true);
        var s_opt: Session = .{
            .home = shelf_home,
            .io = t.io,
            .target = "x86_64_linux",
            .cpu = executable.Target.x86_64_linux.features(),
            .options = shelf_opts_b,
        };
        defer s_opt.deinit();
        _ = try optimizeCached(
            a2,
            t.allocator,
            &s2.m,
            .speed,
            executable.Target.x86_64_linux.vectors(),
            &s_opt,
            false,
        );
        try t.expect(s_opt.hits >= 7);

        var h2: usize = 0;
        const img2 = try measured(a2, t.io, shelf_home, .x86_64_linux, &s2.m, &h2, shelf_opts_b, null);
        try t.expect(h2 >= 7);
        try t.expectEqualSlices(u8, try fresh_b.link(a, sib_b.entry, "b"), try img2.link(a2, s2.entry, "b"));
    }
}

test "parallel clearDevirtTagsCow preserves borrowed input and matches serial clearTagsCow" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var input: ssa.Module = .{};
    const count: usize = 640;
    for (0..count) |i| {
        var b = try ssa.SsaBuilder.init(a, "f", &.{.ptr}, .u32);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const v = try b.load32(p, 0);
        try b.ret(v);
        var f = try b.finish();
        if (i % 2 == 0) {
            for (f.insts.items(.op), f.insts.items(.aux)) |op, *aux| {
                if (op == .load32) aux.* = @intCast(i + 1);
            }
        }
        _ = try input.addFunction(a, f);
    }
    const sites = [_]ssa.Devirt.Site{.{ .slot = 0, .slot_offset = 0 }};
    input.devirt.sites = &sites;

    var ser = input;
    ser.functions = try input.functions.clone(a);
    try ssa.Devirt.clearTagsCow(a, &ser, &input);

    var par = input;
    par.functions = try input.functions.clone(a);
    try clearDevirtTagsCow(a, &par, &input);

    for (0..count) |i| {
        try t.expectEqual(ssa.digest.of(&ser.functions.items[i]), ssa.digest.of(&par.functions.items[i]));
        // Borrowed input retains original tags untouched.
        const want_tag: u32 = if (i % 2 == 0) @intCast(i + 1) else ssa.NONE;
        const in_f = &input.functions.items[i];
        const l32 = mem.findScalar(ssa.Op, in_f.insts.items(.op), .load32).?;
        try t.expectEqual(want_tag, in_f.insts.items(.aux)[l32]);
        try t.expectEqual(ssa.NONE, par.functions.items[i].insts.items(.aux)[l32]);
    }
}
