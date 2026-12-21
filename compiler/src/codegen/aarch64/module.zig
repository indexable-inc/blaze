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

// Integer leaves only. Each accepted instruction writes Rd or has no
// destination. Reject unknown encodings including pending relocation NOPs.
fn leafMask(words: []const u32) Clobbers {
    if (words.len == 0) return .abi;
    var mask: u32 = 0;
    for (words) |word| {
        if (word == enc.RET or word >> 26 == 5 or word >> 24 == 0x54 or
            word & 0x7e000000 == 0x34000000) continue;
        switch (word & 0x1f000000) {
            0x10000000, 0x11000000, 0x12000000, 0x13000000, 0x0a000000, 0x0b000000, 0x1a000000, 0x1b000000 => {},
            else => return .abi,
        }
        mask |= @as(u32, 1) << @truncate(word);
    }
    return .{ .gpr = mask & Clobbers.abi.gpr, .fpr = 0 };
}

const FnCompiled = struct {
    words: std.ArrayListUnmanaged(u32) = .empty,
    calls: std.ArrayListUnmanaged(CallPatch) = .empty,
    addresses: std.ArrayListUnmanaged(FnAddrPatch) = .empty,
    rodata: std.ArrayListUnmanaged(RodataPatch) = .empty,
    globals: std.ArrayListUnmanaged(GlobalPatch) = .empty,
    externs: std.ArrayListUnmanaged(ExternPatch) = .empty,
    frame: CodegenError!u32 = undefined,
};

const CompileBatch = struct {
    module: *const Module,
    mode: CodegenMode,
    order: []usize,
    masks: []const Clobbers,
    arenas: []std.heap.ArenaAllocator,
    results: []FnCompiled,

    fn heavier(module: *const Module, a: usize, b: usize) bool {
        return module.functions.items[a].insts.len > module.functions.items[b].insts.len;
    }

    fn run(batch: *const CompileBatch, job: usize, worker: *work_pool.WorkerCtx) void {
        batch.compile(job, worker.worker_id);
    }

    fn compile(batch: *const CompileBatch, job: usize, worker_id: usize) void {
        const idx = batch.order[job];
        const result = &batch.results[idx];
        const arena = batch.arenas[worker_id].allocator();
        result.* = .{};
        var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer scratch.deinit();
        result.frame = compileFunction(arena, scratch.allocator(), arena, &batch.module.functions.items[idx], batch.mode, batch.masks, &result.words, &result.calls, &result.addresses, &result.rodata, &result.globals, &result.externs);
    }
};

/// Compiles an entire `Module` into a flat, position-independent AArch64 image
/// usable identically in both `MAP_JIT` and standalone Mach-O executables.
pub fn compileModule(allocator: Allocator, module: *const Module, mode: CodegenMode) CodegenError!CompiledModule {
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

    var call_patches: std.ArrayListUnmanaged(CallPatch) = .empty;
    var fn_addr_patches: std.ArrayListUnmanaged(FnAddrPatch) = .empty;
    var rodata_patches: std.ArrayListUnmanaged(RodataPatch) = .empty;

    const count = module.functions.items.len;
    if (count >= 8 or (mode == .native and count > 1)) {
        const order = try scratch.alloc(usize, count);
        for (order, 0..) |*idx, i| idx.* = i;
        std.mem.sortUnstable(usize, order, module, CompileBatch.heavier);
        const results = try scratch.alloc(FnCompiled, count);
        const masks = try scratch.alloc(Clobbers, count);
        @memset(masks, .abi);
        var leaves: usize = 0;
        if (mode == .native) {
            for (order, 0..) |idx, i| {
                for (module.functions.items[idx].insts.items(.op)) |op| {
                    if (op == .call or op == .call_indirect) break;
                } else {
                    std.mem.swap(usize, &order[leaves], &order[i]);
                    leaves += 1;
                }
            }
        }
        const active_arenas = blk: {
            if (count < 8) {
                const workers = try scratch.alloc(std.heap.ArenaAllocator, 1);
                workers[0] = std.heap.ArenaAllocator.init(allocator);
                const batch: CompileBatch = .{ .module = module, .mode = mode, .order = order, .arenas = workers, .results = results, .masks = masks };
                for (order, 0..) |idx, i| {
                    batch.compile(i, 0);
                    if (i < leaves) masks[idx] = leafMask(results[idx].words.items);
                }
                break :blk workers;
            }
            const lease = work_pool.acquireSharedPool() catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return error.WorkerPoolUnavailable,
            };
            defer lease.release();
            const workers = try scratch.alloc(std.heap.ArenaAllocator, lease.pool.threadCount());
            for (workers) |*arena| arena.* = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
            var batch: CompileBatch = .{ .module = module, .mode = mode, .order = order, .arenas = workers, .results = results, .masks = masks };
            if (leaves != 0) lease.pool.parallelForLpt(leaves, &batch, CompileBatch.run);
            if (leaves < count) {
                for (order[0..leaves]) |idx| masks[idx] = leafMask(results[idx].words.items);
                batch.order = order[leaves..];
                std.mem.sortUnstable(usize, batch.order, module, CompileBatch.heavier);
                lease.pool.parallelForLpt(batch.order.len, &batch, CompileBatch.run);
            }
            break :blk workers;
        };
        defer for (active_arenas) |*arena| arena.deinit();

        // Relative branches are already final. Rebase image relocations in source order.
        var total: usize = 0;
        for (results) |*result| {
            out.fn_frame_sizes.appendAssumeCapacity(try result.frame);
            out.fn_byte_offsets.appendAssumeCapacity(@intCast(total * 4));
            total += result.words.items.len;
            if (total > std.math.maxInt(u32) / 4) return error.AdrOutOfRange;
        }
        try out.words.ensureTotalCapacity(allocator, total);
        for (results) |*result| {
            const base: u32 = @intCast(out.words.items.len);
            out.words.appendSliceAssumeCapacity(result.words.items);
            inline for (.{ result.calls.items, result.addresses.items, result.rodata.items, result.globals.items, result.externs.items }) |patches| {
                for (patches) |*patch| patch.word_idx += base;
            }
            try call_patches.appendSlice(scratch, result.calls.items);
            try fn_addr_patches.appendSlice(scratch, result.addresses.items);
            try rodata_patches.appendSlice(scratch, result.rodata.items);
            try out.global_patches.appendSlice(allocator, result.globals.items);
            try out.extern_patches.appendSlice(allocator, result.externs.items);
        }
    } else {
        for (module.functions.items) |*func| {
            const start_word: u32 = @intCast(out.words.items.len);
            out.fn_byte_offsets.appendAssumeCapacity(start_word * 4);
            const frame = try compileFunction(allocator, scratch, scratch, func, mode, &.{}, &out.words, &call_patches, &fn_addr_patches, &rodata_patches, &out.global_patches, &out.extern_patches);
            out.fn_frame_sizes.appendAssumeCapacity(frame);
        }
    }

    // The loader page-aligns the first instruction. Preserve the alignment
    // requested by the most strictly aligned constant after the last function.
    const data_word = std.mem.alignForward(usize, out.words.items.len, @max(1, module.rodata_alignment / 4));
    while (out.words.items.len < data_word) try out.words.append(allocator, 0xd503201f); // NOP
    out.code_words = @intCast(out.words.items.len);

    // Patch all direct inter-function `BL` instructions.
    for (call_patches.items) |cp| {
        const target_word: i64 = @divExact(@as(i64, out.fn_byte_offsets.items[cp.callee]), 4);
        const delta: i64 = target_word - @as(i64, cp.word_idx);
        if (delta < std.math.minInt(i26) or delta > std.math.maxInt(i26)) {
            return error.BranchOutOfRange;
        }
        out.words.items[cp.word_idx] = enc.bl(@intCast(delta));
    }

    for (fn_addr_patches.items) |fp| {
        try patchAddress(out.words.items, fp.word_idx, fp.rd, out.fn_byte_offsets.items[fp.target_fn]);
    }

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

    for (rodata_patches.items) |rp| {
        try patchAddress(out.words.items, rp.word_idx, rp.rd, rodata_base_byte + rp.rodata_offset);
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
