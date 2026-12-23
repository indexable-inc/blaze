const std = @import("std");
const general = @import("../../fast/general.zig").general;
const regalloc_check = @import("../regalloc_check.zig");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const work_pool = @import("../../fast/work_pool.zig");
const Module = ssa.Module;
const types = @import("types.zig");
const common = @import("../common.zig");
const CodegenMode = types.CodegenMode;
const CodegenError = types.CodegenError;
const GlobalPatch = types.GlobalPatch;
const ExternPatch = types.ExternPatch;
const CompiledModule = types.CompiledModule;
const CallPatch = types.CallPatch;
const FnAddrPatch = types.FnAddrPatch;
const RodataPatch = types.RodataPatch;
const function = @import("function.zig");
const compileFunction = function.compileFunction;
const enc = @import("enc.zig");
const unwind_tables = @import("../unwind_tables.zig");

const regalloc = @import("regalloc.zig");
const Clobbers = regalloc.Clobbers;

// x18 belongs to the platform. Nothing may keep a value in it across a call.
const FULL_CALLER_SAVED: u32 = ssa.convention.of(.aapcs64).clobbers.gp | 1 << 18;
const computeArm64ClobberMask = @import("../fn_summary.zig").computeArm64ClobberMask;

const DepBuild = @import("../dep_fn_cache.zig").Build;
const FnCompiled = struct {
    mapped: ?[]const u32 = null,
    words: std.ArrayListUnmanaged(u32) = .empty,
    calls: std.ArrayListUnmanaged(CallPatch) = .empty,
    addresses: std.ArrayListUnmanaged(FnAddrPatch) = .empty,
    rodata: std.ArrayListUnmanaged(RodataPatch) = .empty,
    globals: std.ArrayListUnmanaged(GlobalPatch) = .empty,
    externs: std.ArrayListUnmanaged(ExternPatch) = .empty,
    unwind: types.Unwind = .{},
    is_leaf: bool = true,
    frame: CodegenError!u32 = undefined,
    clobber_mask: u32 = FULL_CALLER_SAVED,

    fn code(r: *const FnCompiled) []const u32 {
        return r.mapped orelse r.words.items;
    }
    fn summarize(r: *const FnCompiled, masks: []const u32) u32 {
        if (r.code().len == 0 or r.externs.items.len != 0) return FULL_CALLER_SAVED;
        // A return through a landing pad passed the unwinder, which keeps none of them.
        if (r.unwind.landings.items.len != 0) return FULL_CALLER_SAVED;
        var mask = computeArm64ClobberMask(r.code());
        // Before relocation direct BLs and address materializations are NOPs.
        // Real BLR and SVC instructions already saturate the decoder's mask.
        for (r.calls.items) |call| mask |= masks[call.callee];
        inline for (.{ r.addresses.items, r.rodata.items, r.globals.items }) |patches| {
            for (patches) |patch| mask |= @as(u32, 1) << patch.rd;
        }
        for (r.globals.items) |p| if (p.target == .thread) {
            mask |= regalloc.thread_lost;
        };
        return mask & FULL_CALLER_SAVED;
    }
};

const opt = @import("../../ir/opt/driver.zig");
const CompileBatch = struct {
    module: *const Module,
    mode: CodegenMode,
    cpu: types.CpuFeatures,

    ipra: Clobbers = .{},
    arenas: []std.heap.ArenaAllocator,
    results: []FnCompiled,
    pending: ?[]bool,
    cache: ?*DepBuild,
    output: opt.OutputAllocator,
    failures: []?anyerror,

    fn leaf(f: *const ssa.Function) bool {
        for (f.insts.items(.op)) |op| if (op == .call or op == .call_indirect) return false;
        return true;
    }
    fn restore(batch: *CompileBatch, cache: *DepBuild, idx: usize, arena: Allocator, scratch: Allocator) !bool {
        const masks = batch.ipra.callee_clobbers orelse return false;
        const rec = try cache.caller(scratch, batch.module, idx, masks) orelse return false;
        const r = &batch.results[idx];
        r.* = .{ .mapped = rec.entry.words, .frame = rec.entry.frame_size, .unwind = .{ .frame = rec.native_frame.?.* } };
        try r.calls.appendSlice(arena, rec.entry.calls);
        r.clobber_mask = r.summarize(masks);
        if (r.clobber_mask != rec.entry.summary.clobber_mask) return error.Corrupt;
        return true;
    }

    fn compile(batch: *CompileBatch, idx: usize, id: usize, core: *opt.chase.CoreScratch) void {
        if (batch.failures[id] != null) {
            batch.results[idx] = .{};
            return;
        }
        const f = &batch.module.functions.items[idx];
        if (batch.pending) |dirty| {
            if (dirty[idx]) opt.finish(batch.output.allocator(), @constCast(batch.module), idx, core) catch |err| {
                batch.failures[id] = err;
                return;
            };
            if (!batch.mode.isSfi() and !leaf(f)) {
                batch.results[idx].is_leaf = false;
                return;
            }
        }
        const result = &batch.results[idx];
        const arena = batch.arenas[id].allocator();
        if (batch.cache) |cache| if (batch.restore(cache, idx, arena, core.allocator()) catch |err| {
            batch.failures[id] = err;
            result.* = .{};
            return;
        }) return;
        result.* = .{};
        result.frame = compileFunction(arena, core.allocator(), arena, f, batch.mode, batch.cpu, batch.ipra.callee_clobbers, &result.words, &result.calls, &result.addresses, &result.rodata, &result.globals, &result.externs, &result.unwind);
        if (f.machine != null) return;
        if (result.unwind.landings.items.len != 0 and (batch.module.personality == null or batch.mode.isSfi())) result.frame = if (result.frame) |_| error.NoUnwindTables else |err| err;
        if (batch.ipra.callee_clobbers) |masks| result.clobber_mask = result.summarize(masks);
    }

    fn callers(batch: *CompileBatch, a: Allocator, team: ?*work_pool.WorkPool, order: []usize, masks: []u32) CodegenError!void {
        if (team != null) {
            // Only publish leaf masks after workers join. Non-leaf targets
            // retain the full ABI throughout the parallel caller pass.
            var count: usize = 0;
            for (batch.results, 0..) |*result, i| {
                if (result.is_leaf) {
                    masks[i] = result.clobber_mask;
                } else {
                    order[count] = i;
                    count += 1;
                }
            }
            return batch.dispatch(team, order[0..count]);
        }
        // Small serial modules propagate transitive masks without pool barriers.
        const Node = struct {
            remaining: usize = 0,
            callers: std.ArrayListUnmanaged(ssa.FnId) = .empty,
        };
        const nodes = try a.alloc(Node, order.len);
        @memset(nodes, .{});
        var end: usize = 0;
        for (batch.results, 0..) |*result, i| {
            if (result.is_leaf) {
                masks[i] = result.clobber_mask;
                continue;
            }
            const f = &batch.module.functions.items[i];
            for (f.insts.items(.op), f.insts.items(.aux)) |op, target| {
                if (op != .call) continue;
                if (target >= nodes.len) return error.UnsupportedOp;
                if (batch.results[target].is_leaf) continue;
                try nodes[target].callers.append(a, @intCast(i));
                nodes[i].remaining += 1;
            }
            if (nodes[i].remaining == 0) {
                order[end] = i;
                end += 1;
            }
        }
        var start: usize = 0;
        while (start < end) {
            const jobs = order[start..end];
            try batch.dispatch(null, jobs);
            start = end;
            for (jobs) |i| {
                masks[i] = batch.results[i].clobber_mask;
                for (nodes[i].callers.items) |caller| {
                    nodes[caller].remaining -= 1;
                    if (nodes[caller].remaining == 0) {
                        order[end] = caller;
                        end += 1;
                    }
                }
            }
        }
        // Remaining functions are recursive or transitively call a cycle.
        // Their initial full masks are already the conservative fixed point.
        for (nodes, 0..) |node, i| {
            if (node.remaining == 0) continue;
            order[end] = i;
            end += 1;
        }
        try batch.dispatch(team, order[start..end]);
    }

    fn dispatch(batch: *CompileBatch, team: ?*work_pool.WorkPool, order: []usize) CodegenError!void {
        if (order.len == 0) return;
        if (team) |pool| {
            opt.dispatch(pool, batch.module, order, batch, compile) catch return error.OutOfMemory;
        } else {
            var core: opt.chase.CoreScratch = undefined;
            core.init(general);
            defer core.deinit();
            for (order, 0..) |i, k| {
                if (k + 1 < order.len) opt.prefetch(&batch.module.functions.items[order[k + 1]]);
                batch.compile(i, 0, &core);
                core.reset();
            }
        }
    }
};

pub fn compileOptimizedModuleFused(allocator: Allocator, module: *Module, mode: CodegenMode, cpu: types.CpuFeatures) !CompiledModule {
    var dirty: []bool = undefined;
    _ = try opt.rounds(allocator, module, .{}, &dirty);
    defer allocator.free(dirty);
    return emit(true, true, allocator, module, mode, cpu, dirty, null);
}

/// Compiles an entire `Module` into a flat, position-independent AArch64 image
/// usable identically in both `MAP_JIT` and standalone Mach-O executables.
pub fn compileModule(allocator: Allocator, module: *const Module, mode: CodegenMode, cpu: types.CpuFeatures) CodegenError!CompiledModule {
    return emit(false, true, allocator, module, mode, cpu, null, null);
}

pub fn compileFullAbi(allocator: Allocator, module: *const Module, mode: CodegenMode, cpu: types.CpuFeatures) CodegenError!CompiledModule {
    return emit(false, false, allocator, module, mode, cpu, null, null);
}

pub fn compileWithDeps(a: Allocator, m: *const Module, cache: *DepBuild) !CompiledModule {
    return emit(false, true, a, m, cache.mode, cache.cpu, null, cache);
}

fn emit(comptime fused: bool, comptime ipra: bool, allocator: Allocator, module: *const Module, mode: CodegenMode, cpu: types.CpuFeatures, pending: ?[]bool, cache: anytype) (if (fused or @TypeOf(cache) != @TypeOf(null)) anyerror else CodegenError)!CompiledModule {
    try regalloc_check.signatures(module);
    var out: CompiledModule = .{};
    errdefer out.deinit(allocator);

    try out.copyGlobals(allocator, module);
    try out.extern_syms.ensureTotalCapacity(allocator, module.extern_syms.items.len);
    for (module.extern_syms.items) |sym| {
        out.extern_syms.appendAssumeCapacity(try allocator.dupe(u8, sym));
    }
    try out.fn_byte_offsets.ensureTotalCapacity(allocator, module.functions.items.len);
    try out.fn_frame_sizes.ensureTotalCapacity(allocator, module.functions.items.len);

    var scratch_arena = std.heap.ArenaAllocator.init(allocator);
    defer scratch_arena.deinit();
    const scratch = scratch_arena.allocator();

    const count = module.functions.items.len;

    var functions: []const unwind_tables.Function = &.{};
    if (count != 0) {
        const order = try scratch.alloc(usize, count);
        const results = try scratch.alloc(FnCompiled, count);
        const masks = if (ipra and !mode.isSfi()) try scratch.alloc(u32, count) else null;
        if (masks) |table| @memset(table, FULL_CALLER_SAVED);
        const lease = if (count >= 16) work_pool.acquireSharedPool() catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.WorkerPoolUnavailable,
        } else null;
        defer if (lease) |owned| owned.release();
        const team = if (lease) |owned| owned.pool else null;
        const lanes = if (team) |pool| pool.threadCount() else 1;
        const workers = try scratch.alloc(std.heap.ArenaAllocator, lanes);
        for (workers) |*arena| arena.* = .init(general);
        defer for (workers) |*arena| arena.deinit();
        const failures = try scratch.alloc(?anyerror, lanes);
        @memset(failures, null);
        var batch = CompileBatch{ .module = module, .mode = mode, .cpu = cpu, .arenas = workers, .results = results, .ipra = .{ .callee_clobbers = masks }, .pending = pending, .cache = cache, .output = .{ .child = allocator }, .failures = failures };
        // Fused jobs classify after optimization. Emit leaves in the first pass.
        var first: usize = 0;
        for (module.functions.items, results, 0..) |*f, *r, i| {
            if (@as(?*DepBuild, cache)) |b| if (b.hits[i]) |hit| {
                const e = hit.entry();
                r.* = .{ .mapped = e.words, .frame = e.frame_size, .clobber_mask = e.summary.clobber_mask };
                continue;
            };
            if (!fused and masks != null) r.is_leaf = CompileBatch.leaf(f);
            if (fused or masks == null or r.is_leaf) {
                order[first] = i;
                first += 1;
            }
        }
        try batch.dispatch(team, order[0..first]);
        if (fused) {
            for (failures) |e| if (e) |err| return err;
        }
        batch.pending = null;
        if (masks) |table| try batch.callers(scratch, team, order, table);

        if (@TypeOf(cache) != @TypeOf(null)) {
            for (failures) |e| if (e) |err| return err;
        }

        // Publish all offsets before workers copy. Each relocation only
        // writes its own function, so patch directly in the destination.
        var total: usize = 0;
        for (results, module.functions.items) |*result, *f| {
            out.fn_frame_sizes.appendAssumeCapacity(try result.frame);
            if (f.machine) |x| total = std.mem.alignForward(usize, total, @max(1, x.alignment / 4));
            out.fn_byte_offsets.appendAssumeCapacity(@intCast(total * 4));
            total += result.code().len;
            if (total > std.math.maxInt(u32) / 4) return error.AdrOutOfRange;
        }
        if (@as(?*DepBuild, cache)) |b| {
            for (results, 0..) |*r, i| {
                if (r.mapped != null) {
                    b.count += 1;
                    continue;
                }
                if (r.unwind.landings.items.len + r.addresses.items.len + r.rodata.items.len + r.globals.items.len + r.externs.items.len != 0) continue;
                try b.capture(i, &module.functions.items[i], r.code(), try r.frame, r.clobber_mask, r.calls.items, if (r.unwind.frame) |*frame| frame else null);
            }
            try b.publish();
        }
        const padded = std.mem.alignForward(usize, total, @max(1, module.rodata_alignment / 4));
        if (padded > std.math.maxInt(u32) / 4) return error.AdrOutOfRange;
        try out.words.ensureTotalCapacity(allocator, padded + (module.rodata.items.len + 3) / 4);
        out.words.items.len = total;

        const Merge = struct {
            results: []const FnCompiled,
            offsets: []const u32,
            words: []u32,
            rodata: i64,
            failures: []?anyerror,
            fn copy(m: *@This(), lane: usize) CodegenError!void {
                const n = m.failures.len;
                for (m.results.len * lane / n..m.results.len * (lane + 1) / n) |i| {
                    const result = &m.results[i];
                    const base = m.offsets[i] / 4;
                    @memcpy(m.words[base..][0..result.code().len], result.code());
                    const end = if (i + 1 < m.offsets.len) m.offsets[i + 1] / 4 else m.words.len;
                    @memset(m.words[base + result.code().len .. end], 0xd503201f); // NOP
                    for (result.calls.items) |cp| {
                        const at = base + cp.word_idx;
                        const delta = @as(i64, m.offsets[cp.callee] / 4) - at;
                        m.words[at] = enc.relink(m.words[at], std.math.cast(i26, delta) orelse return error.BranchOutOfRange);
                    }
                    for (result.addresses.items) |fp| switch (fp.part) {
                        .site => try patchAddress(m.words, base + fp.word_idx, fp.rd, m.offsets[fp.target_fn]),
                        .page, .low => {
                            const at = base + fp.word_idx;
                            m.words[at] = enc.half(m.words[at], fp.part == .low, @as(u64, at) * 4, m.offsets[fp.target_fn]) orelse return error.AdrOutOfRange;
                        },
                    };
                    for (result.rodata.items) |rp| try patchAddress(m.words, base + rp.word_idx, rp.rd, m.rodata + rp.rodata_offset);
                    inline for (.{ result.globals.items, result.externs.items }) |patches| {
                        for (patches) |*patch| patch.word_idx += base;
                    }
                }
            }
            fn run(m: *@This(), lane: usize, _: *work_pool.WorkerCtx) void {
                m.copy(lane) catch |err| {
                    m.failures[lane] = err;
                };
            }
        };
        var merge = Merge{ .results = results, .offsets = out.fn_byte_offsets.items, .words = out.words.items, .rodata = @intCast(padded * 4), .failures = failures };
        if (team) |pool| pool.parallelFor(lanes, &merge, Merge.run) else try merge.copy(0);
        for (failures) |failure| if (failure) |err| return @errorCast(err);
        if (module.personality != null and !mode.isSfi()) {
            const list = try scratch.alloc(unwind_tables.Function, count);
            for (list, results, out.fn_byte_offsets.items) |*f, *r, start| f.* = .{
                .start = start,
                .end = start + @as(u32, @intCast(r.code().len * 4)),
                .frame = if (r.unwind.frame) |*frame| frame else null,
                .landings = try scratch.dupe(types.Landing, r.unwind.landings.items),
            };
            functions = list;
        }
        for (results) |*result| {
            try out.global_patches.appendSlice(allocator, result.globals.items);
            try out.extern_patches.appendSlice(allocator, result.externs.items);
        }
    }

    // The loader page-aligns the first instruction. Preserve the alignment
    // requested by the most strictly aligned constant after the last function.
    const data_word = std.mem.alignForward(usize, out.words.items.len, @max(1, module.rodata_alignment / 4));
    while (out.words.items.len < data_word) try out.words.append(allocator, 0xd503201f); // NOP
    out.code_words = @intCast(out.words.items.len);

    // All relocations use the padded code length.
    const rodata_base_byte: i64 = @as(i64, out.code_words) * 4;
    try out.linkData(allocator, module, @intCast(rodata_base_byte));
    if (module.definitions.items.len != 0) try settle(&out, allocator, module);
    if (module.rodata.items.len > 0) {
        const pad_words = (module.rodata.items.len + 3) / 4;
        const old_len = out.words.items.len;
        try out.words.resize(allocator, old_len + pad_words);
        const dst_bytes = std.mem.sliceAsBytes(out.words.items[old_len..]);
        @memset(dst_bytes, 0);
        @memcpy(dst_bytes[0..module.rodata.items.len], module.rodata.items);
        for (module.vtable_entries.items) |ve| {
            const target: i64 = out.fn_byte_offsets.items[ve.callee];
            const delta = target - (rodata_base_byte + ve.rodata_offset);
            std.mem.writeInt(i32, dst_bytes[ve.rodata_offset..][0..4], std.math.cast(i32, delta) orelse return error.AdrOutOfRange, .little);
        }
    }

    if (module.personality) |id| if (functions.len != 0) {
        if (id >= out.fn_byte_offsets.items.len) return error.InvalidFunctionReference;
        var bytes: std.ArrayListUnmanaged(u8) = .empty;
        out.unwind = unwind_tables.write(scratch, &bytes, @intCast(out.words.items.len * 4), .arm, out.fn_byte_offsets.items[id], functions) catch |err| return switch (err) {
            error.InvalidLanding => error.WrongAllocation,
            else => |e| e,
        };
        out.unwind.entries = try allocator.dupe(unwind_tables.Tables.Entry, out.unwind.entries);
        const at = out.words.items.len;
        try out.words.resize(allocator, at + bytes.items.len / 4);
        @memcpy(std.mem.sliceAsBytes(out.words.items[at..]), bytes.items);
    };
    return out;
}

/// Makes the references to what the module itself defines direct.
fn settle(out: *CompiledModule, a: Allocator, module: *const Module) CodegenError!void {
    const settled = try common.Settled.init(a, module.definitions.items, &out.extern_syms, out.fn_byte_offsets.items);
    defer a.free(settled.places);
    const pointers = try a.dupe(common.DataPointer, out.data_pointers);
    settled.pointers(pointers);
    a.free(out.data_pointers);
    out.data_pointers = pointers;
    var kept: usize = 0;
    for (out.extern_patches.items) |p| {
        const place = settled.places[p.sym_id];
        // An instruction of compiled C would still read an address there.
        if (place != .import and p.part != .site) return error.UnsupportedOp;
        switch (place) {
            .import => |n| {
                out.extern_patches.items[kept] = p;
                out.extern_patches.items[kept].sym_id = n;
                kept += 1;
            },
            .code => |at| try patchAddress(out.words.items, p.word_idx, p.rd, at),
            .global => |at| try out.global_patches.append(a, .{ .word_idx = p.word_idx, .target = .{ .global = at }, .rd = p.rd }),
        }
    }
    out.extern_patches.items.len = kept;
}

// Both loaders place the first word on a 4 KiB boundary.
fn patchAddress(words: []u32, word_idx: u32, rd: u5, target_byte: i64) CodegenError!void {
    const pc_byte: i64 = @as(i64, word_idx) * 4;
    const pc_page: i64 = pc_byte >> 12;
    const target_page: i64 = target_byte >> 12;
    const page_delta = std.math.cast(i21, target_page - pc_page) orelse return error.AdrOutOfRange;
    const page_off: u12 = @intCast(target_byte & 0xFFF);
    words[word_idx] = enc.adrp(rd, page_delta);
    words[word_idx + 1] = enc.addImm(rd, rd, page_off, false);
}

test "store.store_tests. BZFN native callers survive private edits and invalidate on CPU changes" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const other: types.CpuFeatures = .{ .cssc = true };
    for ([_]u64{ 42, 42, 0x1122334455667788, 42, 42, 42 }, [_]types.CpuFeatures{ .{}, .{}, .{}, .{}, other, other }, [_]usize{ 0, 2, 1, 2, 0, 2 }) |value, cpu, hits| {
        var m: Module = .{};
        var leaf = try ssa.SsaBuilder.init(a, "dep", &.{}, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        try leaf.ret(try leaf.constU64(value));
        const id = try m.addFunction(a, try leaf.finish());
        var caller = try ssa.SsaBuilder.init(a, "caller", &.{}, .u64);
        defer caller.deinit();
        caller.switchToBlock(try caller.createBlock());
        try caller.ret(try caller.call(id, .u64, &.{}));
        _ = try m.addFunction(a, try caller.finish());

        var cache: DepBuild = .{ .arena = a, .compiler = @splat(1), .mode = .native, .cpu = cpu, .tier = 0, .store = .{ .io = t.io, .dir = try dir.dir.openDir(t.io, ".", .{}) } };
        defer cache.deinit();
        try cache.prepare(2);
        for (0..2) |i| try cache.consider(@splat(2), &m, i);
        try t.expect(cache.pending[1]);
        const expected = try compileModule(a, &m, .native, cpu);
        const actual = try compileWithDeps(a, &m, &cache);
        try t.expectEqual(hits, cache.count);
        try t.expectEqualSlices(u32, expected.words.items, actual.words.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
    }
}

test "store.store_tests. BZFN parallel callers track register kills, tier and unwind frames" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const Case = struct { sum: bool = false, tier: u8 = 1, hits: usize };
    for ([_]Case{
        .{ .hits = 0 },
        .{ .hits = 17 },
        .{ .sum = true, .hits = 0 },
        .{ .sum = true, .hits = 17 },
        .{ .tier = 2, .hits = 0 },
        .{ .tier = 2, .hits = 17 },
        .{ .hits = 17 },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: Module = .{ .personality = 16 };
        for (0..16) |i| {
            var b = try ssa.SsaBuilder.init(a, "client", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const live = try b.param(0);
            const args = [_]ssa.ValueId{ live, try b.constU64(i) };
            const first = try b.call(16, .u64, &args);
            const second = try b.call(16, .u64, &.{ first, live });
            try b.ret(try b.add(second, live));
            _ = try m.addFunction(a, try b.finish());
        }
        var leaf = try ssa.SsaBuilder.init(a, "dep", &.{ .u64, .u64 }, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        try leaf.ret(if (case.sum) try leaf.add(try leaf.param(0), try leaf.param(1)) else try leaf.constU64(42));
        _ = try m.addFunction(a, try leaf.finish());
        var cache: DepBuild = .{ .arena = a, .compiler = @splat(1), .mode = .native, .cpu = .{}, .tier = case.tier, .lookup = .batched, .store = .{ .io = t.io, .dir = try dir.dir.openDir(t.io, ".", .{}) } };
        defer cache.deinit();
        try cache.prepare(17);
        for (0..17) |i| try cache.consider(@splat(if (i == 16) @as(u8, 1) else 2), &m, i);
        try cache.matchBatch(&m, 2);
        const expected = try compileModule(a, &m, .native, .{});
        const actual = try compileWithDeps(a, &m, &cache);
        try t.expectEqual(case.hits, cache.count);
        try t.expectEqualSlices(u32, expected.words.items, actual.words.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
        try t.expectEqualSlices(u32, expected.fn_byte_offsets.items, actual.fn_byte_offsets.items);
        try t.expectEqualDeep(expected.unwind, actual.unwind);
        for (actual.unwind.entries, 0..) |entry, i| try t.expectEqual(i != 16, entry.at != null);
    }
}
