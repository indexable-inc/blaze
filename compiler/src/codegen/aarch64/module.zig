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
const fn_layout = @import("../fn_layout.zig");

const regalloc = @import("regalloc.zig");
const frequency = @import("../../ir/ssa/mod.zig").frequency;
const Clobbers = regalloc.Clobbers;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const heap = std.heap;
const math = std.math;
const mem = std.mem;

// x18 belongs to the platform. Nothing may keep a value in it across a call.
const FULL_CALLER_SAVED: u32 = ssa.convention.of(.aapcs64).clobbers.gp | 1 << 18;
const computeArm64ClobberMask = @import("../fn_summary.zig").computeArm64ClobberMask;

const saved = @import("../native_store.zig");
const FnCompiled = struct {
    words: ArrayListUnmanaged(u32) = .empty,
    calls: ArrayListUnmanaged(CallPatch) = .empty,
    addresses: ArrayListUnmanaged(FnAddrPatch) = .empty,
    rodata: ArrayListUnmanaged(RodataPatch) = .empty,
    globals: ArrayListUnmanaged(GlobalPatch) = .empty,
    externs: ArrayListUnmanaged(ExternPatch) = .empty,
    unwind: types.Unwind = .{},
    is_leaf: bool = true,
    frame: CodegenError!u32 = undefined,
    clobber_mask: u32 = FULL_CALLER_SAVED,

    pub const Saved = struct {
        words: []u32,
        calls: []CallPatch,
        addresses: []FnAddrPatch,
        rodata: []RodataPatch,
        globals: []GlobalPatch,
        externs: []ExternPatch,
        landings: []types.Landing,
        unwind: ?saved.Frame,
        frame: u32,
        mask: u32,

        pub fn rebind(x: Saved, f: *const ssa.Function) bool {
            inline for (.{ x.calls, x.addresses, x.rodata, x.globals, x.externs }) |patches| {
                for (patches) |*p| if (!p.rebind(f)) return false;
            }
            return true;
        }
    };

    pub fn save(r: *const FnCompiled, size: u32) Saved {
        return .{
            .words = r.words.items,
            .calls = r.calls.items,
            .addresses = r.addresses.items,
            .rodata = r.rodata.items,
            .globals = r.globals.items,
            .externs = r.externs.items,
            .landings = r.unwind.landings.items,
            .unwind = saved.Frame.of(&r.unwind.frame),
            .frame = size,
            .mask = r.clobber_mask,
        };
    }

    pub fn restore(r: *FnCompiled, x: Saved) void {
        r.* = .{
            .words = .fromOwnedSlice(x.words),
            .calls = .fromOwnedSlice(x.calls),
            .addresses = .fromOwnedSlice(x.addresses),
            .rodata = .fromOwnedSlice(x.rodata),
            .globals = .fromOwnedSlice(x.globals),
            .externs = .fromOwnedSlice(x.externs),
            .unwind = .{ .landings = .fromOwnedSlice(x.landings), .frame = if (x.unwind) |u| u.unpack() else null },
            .frame = x.frame,
            .clobber_mask = x.mask,
        };
    }

    fn summarize(r: *const FnCompiled, masks: []const u32) u32 {
        if (r.words.items.len == 0 or r.externs.items.len != 0) return FULL_CALLER_SAVED;
        // A return through a landing pad passed the unwinder, which keeps none of them.
        if (r.unwind.landings.items.len != 0) return FULL_CALLER_SAVED;
        var mask = computeArm64ClobberMask(r.words.items[0 .. r.words.items.len - r.unwind.literals]);
        // Before relocation direct BLs and address materializations are NOPs.
        // Real BLR and SVC instructions already saturate the decoder's mask.
        for (r.calls.items) |call| mask |= masks[call.callee];
        inline for (.{ r.addresses.items, r.rodata.items, r.globals.items }) |patches| {
            for (patches) |patch| mask |= @as(u32, 1) << patch.rd;
        }
        for (r.globals.items) |p| {
            if (p.target == .thread) {
                mask |= regalloc.thread_lost;
            }
        }
        return mask & FULL_CALLER_SAVED;
    }
};

const opt = @import("../../ir/opt.zig");
const CompileBatch = struct {
    module: *const Module,
    mode: CodegenMode,
    cpu: types.CpuFeatures,
    build_local_opt: bool = false,

    store: ?*saved.Store,
    ipra: Clobbers = .{},
    arenas: []heap.ArenaAllocator,
    results: []FnCompiled,
    pending: ?[]bool,
    output: ssa.jobs.Output,
    failures: []?anyerror,

    fn leaf(f: *const ssa.Function) bool {
        for (f.insts.items(.op)) |op| if (op == .call or op == .call_indirect) return false;
        return true;
    }

    fn compile(batch: *CompileBatch, idx: usize, id: usize, core: *ssa.jobs.Scratch) void {
        if (batch.failures[id] != null) return;
        const f = &batch.module.functions.items[idx];
        const trace = @import("../../ir/explain.zig").Trace.get(batch.module, idx);
        if (batch.pending) |dirty| {
            if (dirty[idx]) opt.finish(batch.output.allocator(), batch.module, f, core, trace) catch |err| {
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
        result.* = .{};
        if (f.absent()) {
            result.frame = 0;
            return;
        }
        if (batch.store) |store| {
            const flags: u8 = if (batch.build_local_opt) saved.KeyFlags.build_local_opt else 0;
            const found = store.takeWithFlags(
                arena,
                idx,
                f,
                batch.ipra.callee_clobbers,
                null,
                flags,
                result,
            ) catch |err| {
                result.frame = err;
                return;
            };
            if (found) return;
        }
        const wanted = @import("../../ir/explain.zig").Trace.code(batch.module, idx);
        result.frame = function.compileFunctionWithOpts(
            arena,
            core.allocator(),
            arena,
            f,
            batch.mode,
            batch.cpu,
            batch.ipra.callee_clobbers,
            .{ .build_local_opt = batch.build_local_opt, .module = batch.module },
            &result.words,
            &result.calls,
            &result.addresses,
            &result.rodata,
            &result.globals,
            &result.externs,
            &result.unwind,
            wanted,
        ) catch |err| {
            // A partial instruction stream cannot describe the callee's clobbers.
            result.frame = err;
            return;
        };
        if (f.machine != null) return;
        if (result.unwind.landings.items.len != 0 and (batch.module.personality == null or batch.mode.isSfi())) {
            result.frame = error.NoUnwindTables;
        }
        if (batch.ipra.callee_clobbers) |masks| result.clobber_mask = result.summarize(masks);
    }

    /// What a callee loses is known now. Coldness and profile heat metadata were set upfront.
    fn learn(mask: *u32, result: *const FnCompiled) void {
        comptime std.debug.assert(FULL_CALLER_SAVED & frequency.meta_mask == 0);
        mask.* = (mask.* & frequency.meta_mask) | result.clobber_mask;
    }

    fn callers(
        batch: *CompileBatch,
        a: Allocator,
        team: ?*work_pool.WorkPool,
        order: []usize,
        masks: []u32,
    ) CodegenError!void {
        if (team != null) {
            // Only publish leaf masks after workers join. Non-leaf targets
            // retain the full ABI throughout the parallel caller pass.
            var count: usize = 0;
            for (batch.results, 0..) |*result, i| {
                if (result.is_leaf) {
                    learn(&masks[i], result);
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
            callers: ArrayListUnmanaged(ssa.FnId) = .empty,
        };
        const nodes = try a.alloc(Node, order.len);
        @memset(nodes, .{});
        var end: usize = 0;
        for (batch.results, 0..) |*result, i| {
            if (result.is_leaf) {
                learn(&masks[i], result);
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
                learn(&masks[i], &batch.results[i]);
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
        if (order.len != 0) try ssa.jobs.each(team, batch.module, order, batch, compile);
    }
};

pub const BuildOptions = struct {
    order_functions: bool = false,
    build_local_opt: bool = false,
};

pub fn compileOptimizedModuleFused(
    allocator: Allocator,
    module: *Module,
    mode: CodegenMode,
    cpu: types.CpuFeatures,
) !CompiledModule {
    var dirty: []bool = undefined;
    _ = try opt.rounds(allocator, module, .{}, &dirty);
    defer allocator.free(dirty);
    return emit(true, true, allocator, module, mode, cpu, dirty, null, .{});
}

/// Compiles an entire `Module` into a flat, position-independent AArch64 image
/// usable identically in both `MAP_JIT` and standalone Mach-O executables.
pub fn compileModule(
    allocator: Allocator,
    module: *const Module,
    mode: CodegenMode,
    cpu: types.CpuFeatures,
) CodegenError!CompiledModule {
    return compileStored(allocator, module, mode, cpu, null);
}

pub fn compileFullAbi(
    allocator: Allocator,
    module: *const Module,
    mode: CodegenMode,
    cpu: types.CpuFeatures,
) CodegenError!CompiledModule {
    return emit(false, false, allocator, module, mode, cpu, null, null, .{});
}

pub fn compileStored(
    a: Allocator,
    m: *const Module,
    mode: CodegenMode,
    cpu: types.CpuFeatures,
    store: ?*saved.Store,
) CodegenError!CompiledModule {
    return emit(false, true, a, m, mode, cpu, null, store, .{});
}

pub fn compileStoredWithLayout(
    a: Allocator,
    m: *const Module,
    mode: CodegenMode,
    cpu: types.CpuFeatures,
    store: ?*saved.Store,
    order_functions: bool,
) CodegenError!CompiledModule {
    return emit(false, true, a, m, mode, cpu, null, store, .{ .order_functions = order_functions });
}

pub fn compileStoredWithOptions(
    a: Allocator,
    m: *const Module,
    mode: CodegenMode,
    cpu: types.CpuFeatures,
    store: ?*saved.Store,
    options: BuildOptions,
) CodegenError!CompiledModule {
    return emit(false, true, a, m, mode, cpu, null, store, options);
}

fn emit(
    comptime fused: bool,
    comptime ipra: bool,
    allocator: Allocator,
    module: *const Module,
    mode: CodegenMode,
    cpu: types.CpuFeatures,
    pending: ?[]bool,
    store: ?*saved.Store,
    options: BuildOptions,
) (if (fused) anyerror else CodegenError)!CompiledModule {
    const order_functions = options.order_functions;
    const build_local_opt = options.build_local_opt and !mode.isSfi();
    try regalloc_check.signatures(module);
    var out: CompiledModule = .{};
    errdefer out.deinit(allocator);

    try out.copyGlobals(allocator, module);
    try out.extern_syms.ensureTotalCapacity(allocator, module.extern_syms.items.len);
    for (module.extern_syms.items) |sym| {
        out.extern_syms.appendAssumeCapacity(try allocator.dupe(u8, sym));
    }
    try out.fn_byte_offsets.ensureTotalCapacity(allocator, module.functions.items.len);
    try out.fn_byte_lens.ensureTotalCapacity(allocator, module.functions.items.len);
    try out.fn_frame_sizes.ensureTotalCapacity(allocator, module.functions.items.len);

    var scratch_arena = heap.ArenaAllocator.init(allocator);
    defer scratch_arena.deinit();
    const scratch = scratch_arena.allocator();

    const count = module.functions.items.len;

    var functions: []const unwind_tables.Function = &.{};
    if (count != 0) {
        const order = try scratch.alloc(usize, count);
        const results = try scratch.alloc(FnCompiled, count);
        const masks = if (ipra and !mode.isSfi()) try scratch.alloc(u32, count) else null;
        if (masks) |table| {
            var any_profile = false;
            for (module.functions.items) |*f| {
                if (f.profile_count != 0) {
                    any_profile = true;
                    break;
                }
            }
            for (table, module.functions.items) |*mask, *f| {
                mask.* = FULL_CALLER_SAVED | frequency.encodeMaskMeta(
                    any_profile,
                    f.profile_count,
                    f.attrs.cold or f.attrs.noreturn_,
                );
            }
        }
        const lease = if (count >= 16) work_pool.acquireSharedPool() catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.WorkerPoolUnavailable,
        } else null;
        defer if (lease) |owned| owned.release();
        const team = if (lease) |owned| owned.pool else null;
        const lanes = if (team) |pool| pool.threadCount() else 1;
        const workers = try scratch.alloc(heap.ArenaAllocator, lanes);
        // Only parallel workers require a thread-safe allocator.
        for (workers) |*arena| arena.* = .init(if (team != null) general else allocator);
        defer for (workers) |*arena| arena.deinit();
        const failures = try scratch.alloc(?anyerror, lanes);
        @memset(failures, null);
        var batch = CompileBatch{
            .store = store,
            .module = module,
            .mode = mode,
            .cpu = cpu,
            .build_local_opt = build_local_opt,
            .arenas = workers,
            .results = results,
            .ipra = .{ .callee_clobbers = masks },
            .pending = pending,
            .output = .{ .child = allocator },
            .failures = failures,
        };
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
        for (results) |*result| {
            out.fn_frame_sizes.appendAssumeCapacity(try result.frame);
            const byte_len = math.cast(u32, result.words.items.len * 4) orelse return error.AdrOutOfRange;
            out.fn_byte_lens.appendAssumeCapacity(byte_len);
        }
        const layout_order = if (order_functions and !mode.isSfi() and count > 2)
            try fn_layout.order(scratch, module, out.fn_byte_lens.items)
        else blk: {
            const seq = try scratch.alloc(u32, count);
            for (seq, 0..) |*slot, i| slot.* = @intCast(i);
            break :blk seq;
        };
        out.fn_byte_offsets.items.len = count;
        var total: usize = 0;
        for (layout_order) |id| {
            const result = &results[id];
            const f = &module.functions.items[id];
            if (f.machine) |x| {
                const align_words = @max(1, x.alignment / 4);
                const aligned = mem.alignForward(u64, total, align_words);
                if (aligned > math.maxInt(u32) / 4) return error.AdrOutOfRange;
                total = @intCast(aligned);
            }
            if (total > math.maxInt(u32) / 4) return error.AdrOutOfRange;
            out.fn_byte_offsets.items[id] = @intCast(total * 4);
            total += result.words.items.len;
            if (total > math.maxInt(u32) / 4) return error.AdrOutOfRange;
        }
        const slot_ends = try scratch.alloc(u32, count);
        for (layout_order, 0..) |id, pos| {
            const next_word: usize = if (pos + 1 < layout_order.len)
                out.fn_byte_offsets.items[layout_order[pos + 1]] / 4
            else
                total;
            slot_ends[id] = @intCast(next_word);
        }
        if (store) |s| try s.capture(results);
        const padded = mem.alignForward(usize, total, @max(1, module.rodata_alignment / 4));
        if (padded > math.maxInt(u32) / 4) return error.AdrOutOfRange;
        try out.words.ensureTotalCapacity(allocator, padded + (module.rodata.items.len + 3) / 4);
        out.words.items.len = total;

        const Merge = struct {
            results: []const FnCompiled,
            offsets: []const u32,
            slot_ends: []const u32,
            words: []u32,
            rodata: i64,
            failures: []?anyerror,

            fn copy(m: *@This(), lane: usize) CodegenError!void {
                const n = m.failures.len;
                for (m.results.len * lane / n..m.results.len * (lane + 1) / n) |i| {
                    const result = &m.results[i];
                    const base = m.offsets[i] / 4;
                    @memcpy(m.words[base..][0..result.words.items.len], result.words.items);
                    const end = m.slot_ends[i];
                    @memset(m.words[base + result.words.items.len .. end], 0xd503201f); // NOP
                    for (result.calls.items) |cp| {
                        const at = base + cp.word_idx;
                        const delta = @as(i64, m.offsets[cp.callee] / 4) - at;
                        m.words[at] = enc.relink(
                            m.words[at],
                            math.cast(i26, delta) orelse return error.BranchOutOfRange,
                        );
                    }
                    for (result.addresses.items) |fp| switch (fp.part) {
                        .site => try patchAddress(m.words, base + fp.word_idx, fp.rd, m.offsets[fp.target_fn]),
                        .page, .low => {
                            const at = base + fp.word_idx;
                            m.words[at] = enc.half(
                                m.words[at],
                                fp.part == .low,
                                @as(u64, at) * 4,
                                m.offsets[fp.target_fn],
                            ) orelse return error.AdrOutOfRange;
                        },
                        // Only the distance of a thread-local has these.
                        .high, .upper, .lower => return error.UnsupportedOp,
                    };
                    for (result.rodata.items) |rp| {
                        try patchAddress(m.words, base + rp.word_idx, rp.rd, m.rodata + rp.rodata_offset);
                    }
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
        var merge = Merge{
            .results = results,
            .offsets = out.fn_byte_offsets.items,
            .slot_ends = slot_ends,
            .words = out.words.items,
            .rodata = @intCast(padded * 4),
            .failures = failures,
        };
        if (team) |pool| pool.parallelFor(lanes, &merge, Merge.run) else try merge.copy(0);
        for (failures) |failure| if (failure) |err| return @errorCast(err);
        var has_asm_cfi = false;
        for (module.functions.items) |f| {
            if (f.machine) |machine| {
                if (machine.cfi.len != 0) {
                    has_asm_cfi = true;
                    break;
                }
            }
        }
        if ((module.personality != null or has_asm_cfi) and !mode.isSfi()) {
            var list: std.ArrayList(unwind_tables.Function) = try .initCapacity(scratch, count);
            for (layout_order) |id| {
                const r = &results[id];
                const start = out.fn_byte_offsets.items[id];
                const len: u32 = @intCast(r.words.items.len * 4);
                if (len == 0) continue;
                const slot_end = slot_ends[id] * 4;
                if (module.functions.items[id].machine) |machine| {
                    if (machine.cfi.len != 0) {
                        unwind_tables.appendRaw(scratch, &list, start, len, machine.cfi) catch |err|
                            return switch (err) {
                                error.InvalidLanding => error.WrongAllocation,
                                else => |e| e,
                            };
                        if (start + len < slot_end) {
                            try list.append(scratch, .{ .start = start + len, .end = slot_end, .frame = null });
                        }
                        continue;
                    }
                }
                try list.append(scratch, .{
                    .start = start,
                    .end = start + len,
                    .frame = if (r.unwind.frame) |*frame| frame else null,
                    .landings = try scratch.dupe(types.Landing, r.unwind.landings.items),
                });
                if (r.unwind.frame != null and start + len < slot_end) {
                    try list.append(scratch, .{ .start = start + len, .end = slot_end, .frame = null });
                }
            }
            if (padded > total and list.items.len != 0) {
                const last = list.items[list.items.len - 1];
                if (last.frame != null or last.raw != null) {
                    try list.append(scratch, .{
                        .start = @intCast(total * 4),
                        .end = @intCast(padded * 4),
                        .frame = null,
                    });
                }
            }
            functions = list.items;
        }
        for (results) |*result| {
            try out.global_patches.appendSlice(allocator, result.globals.items);
            try out.extern_patches.appendSlice(allocator, result.externs.items);
        }
    }

    // The loader page-aligns the first instruction. Preserve the alignment
    // requested by the most strictly aligned constant after the last function.
    const data_word = mem.alignForward(usize, out.words.items.len, @max(1, module.rodata_alignment / 4));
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
        const dst_bytes = mem.sliceAsBytes(out.words.items[old_len..]);
        @memset(dst_bytes, 0);
        @memcpy(dst_bytes[0..module.rodata.items.len], module.rodata.items);
        for (module.vtable_entries.items) |ve| {
            const target: i64 = out.fn_byte_offsets.items[ve.callee];
            const delta = target - (rodata_base_byte + ve.rodata_offset);
            mem.writeInt(
                i32,
                dst_bytes[ve.rodata_offset..][0..4],
                math.cast(i32, delta) orelse return error.AdrOutOfRange,
                .little,
            );
        }
    }

    if (functions.len != 0) {
        const personality_off: ?u32 = if (module.personality) |id| blk: {
            if (id >= out.fn_byte_offsets.items.len) return error.InvalidFunctionReference;
            break :blk out.fn_byte_offsets.items[id];
        } else null;
        var bytes: ArrayListUnmanaged(u8) = .empty;
        var unwind = unwind_tables.write(
            scratch,
            &bytes,
            @intCast(out.words.items.len * 4),
            .arm,
            personality_off,
            functions,
        ) catch |err| return switch (err) {
            error.InvalidLanding => error.WrongAllocation,
            else => |e| e,
        };
        // Error cleanup may only free entries owned by the output allocator.
        unwind.entries = try allocator.dupe(unwind_tables.Tables.Entry, unwind.entries);
        out.unwind = unwind;
        const at = out.words.items.len;
        std.debug.assert(bytes.items.len % 4 == 0);
        try out.words.resize(allocator, at + bytes.items.len / 4);
        @memcpy(mem.sliceAsBytes(out.words.items[at..]), bytes.items);
    }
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
            .global => |at| try out.global_patches.append(a, .{
                .word_idx = p.word_idx,
                .target = .{ .global = at },
                .rd = p.rd,
            }),
        }
    }
    out.extern_patches.items.len = kept;
}

// Both loaders place the first word on a 4 KiB boundary.
fn patchAddress(words: []u32, word_idx: u32, rd: u5, target_byte: i64) CodegenError!void {
    const pc_byte: i64 = @as(i64, word_idx) * 4;
    const pc_page: i64 = pc_byte >> 12;
    const target_page: i64 = target_byte >> 12;
    const page_delta = math.cast(i21, target_page - pc_page) orelse return error.AdrOutOfRange;
    const page_off: u12 = @intCast(target_byte & 0xFFF);
    words[word_idx] = enc.adrp(rd, page_delta);
    words[word_idx + 1] = enc.addImm(rd, rd, page_off, false);
}

test "rust.mono native callers survive a changed constant but not a changed CPU" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const other: types.CpuFeatures = .{ .cssc = true };
    for ([_]u64{ 42, 42, 0x1122334455667788, 42, 42, 42 }, [_]types.CpuFeatures{
        .{},
        .{},
        .{},
        .{},
        other,
        other,
    }, [_]usize{ 0, 2, 1, 2, 0, 2 }) |value, cpu, hits| {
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

        var cache = try saved.Store.open(
            a,
            t.io,
            try dir.dir.realPathFileAlloc(t.io, ".", a),
            .{ .name = "dep" },
            .aarch64_macos,
            cpu,
            &m,
        );
        const expected = try compileModule(a, &m, .native, cpu);
        const actual = try compileStored(a, &m, .native, cpu, &cache);
        try t.expectEqual(hits, cache.pack.hits);
        try t.expectEqualSlices(u32, expected.words.items, actual.words.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
    }
}

test "rust.mono native parallel callers track register kills, tier and unwind frames" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const Case = struct { sum: bool = false, tier: saved.Goal = .build, hits: usize };
    for ([_]Case{
        .{ .hits = 0 },
        .{ .hits = 17 },
        .{ .sum = true, .hits = 0 },
        .{ .sum = true, .hits = 17 },
        .{ .tier = .speed, .hits = 0 },
        .{ .tier = .speed, .hits = 17 },
        // Prior `.build` rows survive compaction from the `.sum = true` variant and stay isolated from `.speed`.
        .{ .hits = 17 },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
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
        const x = try leaf.param(0);
        const y = try leaf.param(1);
        // The sum needs a register of its own, because both parameters are read again. The constant needs only x0.
        try leaf.ret(if (case.sum) try leaf.sub(try leaf.add(x, y), try leaf.mul(x, y)) else try leaf.constU64(42));
        _ = try m.addFunction(a, try leaf.finish());
        var cache = try saved.Store.open(
            a,
            t.io,
            try dir.dir.realPathFileAlloc(t.io, ".", a),
            .{ .name = "parallel", .goal = case.tier },
            .aarch64_macos,
            .{},
            &m,
        );
        const expected = try compileModule(a, &m, .native, .{});
        const actual = try compileStored(a, &m, .native, .{}, &cache);
        try t.expectEqual(case.hits, cache.pack.hits);
        try t.expectEqualSlices(u32, expected.words.items, actual.words.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
        try t.expectEqualSlices(u32, expected.fn_byte_offsets.items, actual.fn_byte_offsets.items);
        try t.expectEqualDeep(expected.unwind, actual.unwind);
        for (actual.unwind.entries, 0..) |entry, i| try t.expectEqual(i != 16, entry.at != null);
    }
}

test "aarch64 IPRA preserves PGO metadata across learn and rekeys native-1 on callee heat shifts" {
    const t = std.testing;
    // Direct check that learn() preserves rare + profiled + heat bits and stays disjoint from ABI clobbers.
    var mask: u32 = FULL_CALLER_SAVED | frequency.encodeMaskMeta(true, 4096, false);
    const leaf_result: FnCompiled = .{ .clobber_mask = 0x3 };
    CompileBatch.learn(&mask, &leaf_result);
    try t.expectEqual(@as(u32, 0x3), mask & ~frequency.meta_mask);
    try t.expectEqual(@as(?u6, frequency.encodeHeat(4096)), frequency.maskHeat(mask));
    try t.expect(!frequency.marked(mask));

    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const root = try dir.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(root);

    const Step = struct { hot: u64, zero: u64, want_hits: usize };
    for ([_]Step{
        .{ .hot = 4096, .zero = 0, .want_hits = 0 },
        .{ .hot = 4096, .zero = 0, .want_hits = 3 },
        .{ .hot = 0, .zero = 4096, .want_hits = 0 },
        .{ .hot = 0, .zero = 4096, .want_hits = 3 },
        // Same log2 bucket (4096 -> 4200): caller and unchanged callee 0 both hit.
        .{ .hot = 0, .zero = 4200, .want_hits = 2 },
    }) |step| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: Module = .{};
        for ([_]u64{ step.hot, step.zero }, 0..) |cnt, k| {
            var lb = try ssa.SsaBuilder.init(a, "leaf", &.{.u64}, .u64);
            defer lb.deinit();
            lb.switchToBlock(try lb.createBlock());
            try lb.ret(try lb.add(try lb.param(0), try lb.constU64(k + 11)));
            var lf = try lb.finish();
            lf.profile_count = cnt;
            _ = try m.addFunction(a, lf);
        }
        var cb = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
        defer cb.deinit();
        const entry = try cb.createBlock();
        const arm0 = try cb.createBlock();
        const arm1 = try cb.createBlock();
        const join = try cb.createBlock();
        cb.switchToBlock(entry);
        const x = try cb.param(0);
        try cb.branch(x, arm0, arm1);
        cb.switchToBlock(arm0);
        try cb.writeVar(0, arm0, try cb.call(0, .u64, &.{x}));
        try cb.jump(join);
        cb.switchToBlock(arm1);
        try cb.writeVar(0, arm1, try cb.call(1, .u64, &.{x}));
        try cb.jump(join);
        cb.switchToBlock(join);
        try cb.ret(try cb.readVar(0, join));
        var cf = try cb.finish();
        cf.profile_count = 5000;
        _ = try m.addFunction(a, cf);

        var cache = try saved.Store.open(a, t.io, root, .{ .name = "arm-pgo-rekey" }, .aarch64_macos, .{}, &m);
        const got = try compileStored(a, &m, .native, .{}, &cache);
        const fresh = try compileModule(a, &m, .native, .{});
        try t.expectEqual(step.want_hits, cache.pack.hits);
        try t.expectEqualSlices(u32, fresh.words.items, got.words.items);
    }
}
