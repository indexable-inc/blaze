const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa.zig");
const work_pool = @import("../../fast/work_pool.zig");
const Module = ssa.Module;
const types = @import("types.zig");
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

const Clobbers = @import("regalloc.zig").Clobbers;

const FULL_CALLER_SAVED: u32 = (1 << 19) - 1;
const computeArm64ClobberMask = @import("../../store/fn_summary.zig").computeArm64ClobberMask;

const FnCompiled = struct {
    words: std.ArrayListUnmanaged(u32) = .empty,
    calls: std.ArrayListUnmanaged(CallPatch) = .empty,
    addresses: std.ArrayListUnmanaged(FnAddrPatch) = .empty,
    rodata: std.ArrayListUnmanaged(RodataPatch) = .empty,
    globals: std.ArrayListUnmanaged(GlobalPatch) = .empty,
    externs: std.ArrayListUnmanaged(ExternPatch) = .empty,
    is_leaf: bool = true,
    frame: CodegenError!u32 = undefined,
    clobber_mask: u32 = FULL_CALLER_SAVED,

    fn summarize(r: *const FnCompiled, masks: []const u32) u32 {
        if (r.words.items.len == 0 or r.externs.items.len != 0) return FULL_CALLER_SAVED;
        var mask = computeArm64ClobberMask(r.words.items);
        // Before relocation direct BLs and address materializations are NOPs.
        // Real BLR and SVC instructions already saturate the decoder's mask.
        for (r.calls.items) |call| mask |= masks[call.callee];
        inline for (.{ r.addresses.items, r.rodata.items, r.globals.items }) |patches| {
            for (patches) |patch| mask |= @as(u32, 1) << patch.rd;
        }
        return mask & FULL_CALLER_SAVED;
    }
};

const opt = @import("../../ir/opt/driver.zig");
const CompileBatch = struct {
    module: *const Module,
    mode: CodegenMode,

    ipra: Clobbers = .{},
    arenas: []std.heap.ArenaAllocator,
    results: []FnCompiled,
    pending: ?[]bool,
    output: opt.OutputAllocator,
    failures: []?anyerror,

    fn leaf(f: *const ssa.Function) bool {
        for (f.insts.items(.op)) |op| if (op == .call or op == .call_indirect) return false;
        return true;
    }
    fn compile(batch: *CompileBatch, idx: usize, id: usize, core: *opt.chase.CoreScratch) void {
        if (batch.failures[id] != null) return;
        const f = &batch.module.functions.items[idx];
        if (batch.pending) |dirty| {
            if (dirty[idx]) opt.finish(batch.output.allocator(), @constCast(batch.module), idx, core) catch |err| {
                batch.failures[id] = err;
                return;
            };
            if (batch.mode == .native and !leaf(f)) {
                batch.results[idx].is_leaf = false;
                return;
            }
        }
        const result = &batch.results[idx];
        const arena = batch.arenas[id].allocator();
        result.* = .{};
        result.frame = compileFunction(arena, core.allocator(), arena, f, batch.mode, batch.ipra.callee_clobbers, &result.words, &result.calls, &result.addresses, &result.rodata, &result.globals, &result.externs);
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
            core.init(std.heap.smp_allocator);
            defer core.deinit();
            for (order, 0..) |i, k| {
                if (k + 1 < order.len) opt.prefetch(&batch.module.functions.items[order[k + 1]]);
                batch.compile(i, 0, &core);
                core.reset();
            }
        }
    }
};

pub fn compileOptimizedModuleFused(allocator: Allocator, module: *Module, mode: CodegenMode) !CompiledModule {
    var dirty: []bool = undefined;
    _ = try opt.rounds(allocator, module, .{}, &dirty);
    defer allocator.free(dirty);
    return emit(true, true, allocator, module, mode, dirty);
}

/// Compiles an entire `Module` into a flat, position-independent AArch64 image
/// usable identically in both `MAP_JIT` and standalone Mach-O executables.
pub fn compileModule(allocator: Allocator, module: *const Module, mode: CodegenMode) CodegenError!CompiledModule {
    return emit(false, true, allocator, module, mode, null);
}

pub fn compileFullAbi(allocator: Allocator, module: *const Module, mode: CodegenMode) CodegenError!CompiledModule {
    return emit(false, false, allocator, module, mode, null);
}

fn emit(comptime fused: bool, comptime ipra: bool, allocator: Allocator, module: *const Module, mode: CodegenMode, pending: ?[]bool) (if (fused) anyerror else CodegenError)!CompiledModule {
    var out: CompiledModule = .{};
    errdefer out.deinit(allocator);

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

    if (count != 0) {
        const order = try scratch.alloc(usize, count);
        const results = try scratch.alloc(FnCompiled, count);
        const masks = if (ipra and mode == .native) try scratch.alloc(u32, count) else null;
        if (masks) |table| @memset(table, FULL_CALLER_SAVED);
        const lease = if (count >= 16) work_pool.acquireSharedPool() catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.WorkerPoolUnavailable,
        } else null;
        defer if (lease) |owned| owned.release();
        const team = if (lease) |owned| owned.pool else null;
        const lanes = if (team) |pool| pool.threadCount() else 1;
        const workers = try scratch.alloc(std.heap.ArenaAllocator, lanes);
        for (workers) |*arena| arena.* = .init(std.heap.smp_allocator);
        defer for (workers) |*arena| arena.deinit();
        const failures = try scratch.alloc(?anyerror, lanes);
        @memset(failures, null);
        var batch = CompileBatch{ .module = module, .mode = mode, .arenas = workers, .results = results, .ipra = .{ .callee_clobbers = masks }, .pending = pending, .output = .{ .child = allocator }, .failures = failures };
        // Fused jobs classify after optimization. Emit leaves in the first pass.
        var first: usize = 0;
        for (module.functions.items, results, 0..) |*f, *r, i| {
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

        // Publish all offsets before workers copy. Each relocation only
        // writes its own function, so patch directly in the destination.
        var total: usize = 0;
        for (results) |*result| {
            out.fn_frame_sizes.appendAssumeCapacity(try result.frame);
            out.fn_byte_offsets.appendAssumeCapacity(@intCast(total * 4));
            total += result.words.items.len;
            if (total > std.math.maxInt(u32) / 4) return error.AdrOutOfRange;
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
                    @memcpy(m.words[base..][0..result.words.items.len], result.words.items);
                    for (result.calls.items) |cp| {
                        const at = base + cp.word_idx;
                        const delta = @as(i64, m.offsets[cp.callee] / 4) - at;
                        m.words[at] = enc.bl(std.math.cast(i26, delta) orelse return error.BranchOutOfRange);
                    }
                    for (result.addresses.items) |fp| try patchAddress(m.words, base + fp.word_idx, fp.rd, m.offsets[fp.target_fn]);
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

    return out;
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
