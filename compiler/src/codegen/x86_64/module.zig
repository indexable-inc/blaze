const std = @import("std");
const builtin = @import("builtin");
const general = @import("../../fast/general.zig").general;
const FastArena = @import("../../fast/arena.zig");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const frequency = ssa.frequency;
const common = @import("../common.zig");
const saved = @import("../native_store.zig");
const squeeze = @import("../../fast/squeeze.zig");
const tables = @import("../unwind_tables.zig");
const work_pool = @import("../../fast/work_pool.zig");
const decode = @import("regalloc_decode.zig");
const x86 = @import("../x86_64.zig");
const fn_layout = @import("../fn_layout.zig");
const CodegenMode = x86.CodegenMode;
const CodegenError = x86.CodegenError;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const assert = std.debug.assert;

pub const CompiledModule = struct {
    bytes: ArrayListUnmanaged(u8) = .empty,
    code_len: u32 = 0,
    /// Start of split cold tails inside `bytes[0..code_len]`, or `0` when no functions were split.
    cold_code_offset: u32 = 0,
    fn_byte_offsets: ArrayListUnmanaged(u32) = .empty,
    fn_byte_lens: ArrayListUnmanaged(u32) = .empty,
    fn_frame_sizes: ArrayListUnmanaged(u32) = .empty,
    /// One for each function, or none at all. The caller keeps them.
    names: []const []const u8 = &.{},
    /// The libraries of Linux that the image loads besides the C library's and those of `libraries`. The caller keeps
    /// them.
    needed: []const common.Needed = &.{},
    /// What the image loads besides what its imports name: paths for macOS, and for Linux files of
    /// `fast/system_libraries.zig`, of which it names those that it uses. The caller keeps them.
    libraries: []const []const u8 = &.{},
    // Embedders can supply borrowed initializers for externally laid out globals.
    globals: []const u8 = &.{},
    globals_alignment: u32 = 1,
    owned_globals: []u8 = &.{},
    threads: ssa.Threads = .{},
    sections: []const ssa.Section = &.{},
    global_patches: ArrayListUnmanaged(common.GlobalPatch) = .empty,
    extern_patches: ArrayListUnmanaged(common.ExternPatch) = .empty,
    extern_syms: ArrayListUnmanaged([]u8) = .empty,
    fields: std.ArrayList(ssa.Machine.Field) = .empty,
    failed_field: ?*?ssa.Machine.Field.Origin = null,
    data_pointers: []const common.DataPointer = &.{},
    unwind: tables.Tables = .{},

    pub fn deinit(self: *CompiledModule, a: Allocator) void {
        a.free(self.owned_globals);
        a.free(self.data_pointers);
        self.fields.deinit(a);
        a.free(self.unwind.entries);
        a.free(self.threads.offsets);
        ssa.Section.free(self.sections, a);
        self.global_patches.deinit(a);
        self.extern_patches.deinit(a);
        for (self.extern_syms.items) |name| a.free(name);
        self.extern_syms.deinit(a);
        self.bytes.deinit(a);
        self.fn_byte_offsets.deinit(a);
        self.fn_byte_lens.deinit(a);
        self.fn_frame_sizes.deinit(a);
        self.* = .{};
    }

    pub fn asBytes(self: *const CompiledModule) []const u8 {
        return self.bytes.items;
    }

    pub fn functionBytes(self: *const CompiledModule, id: ssa.FnId) []const u8 {
        return self.bytes.items[self.fn_byte_offsets.items[id]..][0..self.fn_byte_lens.items[id]];
    }
};

/// The bytes that the address of a thread-local takes, whatever the system: Windows needs all of them.
/// The code there may change rcx and the flags, and leaves the address in rax.
pub const thread_site = 26;
const thread_lost: u32 = (1 << 0) | (1 << 1);

pub fn fullCallerSaved(mode: CodegenMode) u32 {
    return ssa.convention.of(if (mode == .native_windows) .win64 else .sysv).clobbers.gp;
}

pub fn fullFpCallerSaved(mode: CodegenMode) u16 {
    return @intCast(ssa.convention.of(if (mode == .native_windows) .win64 else .sysv).clobbers.fp);
}

const Bytes = ArrayListUnmanaged(u8);
// The patch index counts output elements (bytes here, u32 words on Arm).
// For rel32 it names the first byte of the displacement, for a thread-local the first byte of `thread_site`.
pub const Relocation = union(enum) {
    call: common.CallPatch,
    function: common.FnAddrPatch,
    data: common.RodataPatch,
    global: common.GlobalPatch,
    external: common.ExternPatch,
};

// x86 measures rel32 from the end of the instruction, including its displacement.
pub fn patch(b: *Bytes, end: usize, target: usize) CodegenError!void {
    return patchSlice(b.items, end, target);
}

fn patchSlice(bytes: []u8, end: usize, target: usize) CodegenError!void {
    if (end < 4 or end > bytes.len) return error.BranchOutOfRange;
    const delta = @as(i128, target) - @as(i128, end);
    const rel = math.cast(i32, delta) orelse return error.BranchOutOfRange;
    mem.writeInt(i32, bytes[end - 4 ..][0..4], rel, .little);
}

/// Cross-split intra-function `rel32` branch crossing `cold_split_offset` in an unsplit
/// `FunctionCode.bytes` stream. Patched during module layout once hot and cold regions are placed.
pub const SplitBranch = struct {
    disp_off: u32,
    target_off: u32,
};

pub const FunctionCode = struct {
    bytes: Bytes = .empty,
    /// Zero-copy slice borrowed from the open native pack on cache hits; empty on fresh lowers.
    borrowed_bytes: []const u8 = &.{},
    refs: ArrayListUnmanaged(Relocation) = .empty,
    landings: ArrayListUnmanaged(common.Landing) = .empty,
    split_branches: ArrayListUnmanaged(SplitBranch) = .empty,
    cold_split_offset: u32 = 0,
    frame: CodegenError!u32 = undefined,
    unwinding: ?tables.Frame = null,
    is_leaf: bool = true,
    clobber_mask: u32 = 0,
    fp_clobber_mask: u16 = 0,

    pub inline fn codeBytes(r: *const FunctionCode) []const u8 {
        return if (r.borrowed_bytes.len != 0) r.borrowed_bytes else r.bytes.items;
    }

    pub const Saved = struct {
        bytes: []const u8,
        refs: []Relocation,
        landings: []common.Landing,
        split_branches: []SplitBranch,
        cold_split_offset: u32,
        frame: u32,
        unwinding: ?saved.Frame,
        mask: u32,
        fp_mask: u16,

        const Meta = struct {
            refs: []Relocation,
            landings: []common.Landing,
            split_branches: []SplitBranch,
            cold_split_offset: u32,
            frame: u32,
            unwinding: ?saved.Frame,
            mask: u32,
            fp_mask: u16,
        };

        pub fn encodeRow(w: *squeeze.Writer, x: *const Saved) Allocator.Error!void {
            const code_len = math.cast(u32, x.bytes.len) orelse return error.OutOfMemory;
            try w.bytes.ensureUnusedCapacity(w.a, 4 + x.bytes.len);
            w.bytes.appendSliceAssumeCapacity(&mem.toBytes(mem.nativeToLittle(u32, code_len)));
            w.bytes.appendSliceAssumeCapacity(x.bytes);
            const meta: Meta = .{
                .refs = x.refs,
                .landings = x.landings,
                .split_branches = x.split_branches,
                .cold_split_offset = x.cold_split_offset,
                .frame = x.frame,
                .unwinding = x.unwinding,
                .mask = x.mask,
                .fp_mask = x.fp_mask,
            };
            try w.one(Meta, &meta);
        }

        pub fn decodeRow(r: *squeeze.Reader, a: Allocator) squeeze.Reader.Error!Saved {
            if (r.bytes.len < 4) return error.OutOfStep;
            const code_len = mem.readInt(u32, r.bytes[0..4], .little);
            if (code_len > r.bytes.len - 4) return error.OutOfStep;
            const code = r.bytes[4 .. 4 + code_len];
            r.bytes = r.bytes[4 + code_len ..];
            const meta = try r.one(a, Meta);
            return .{
                .bytes = code,
                .refs = meta.refs,
                .landings = meta.landings,
                .split_branches = meta.split_branches,
                .cold_split_offset = meta.cold_split_offset,
                .frame = meta.frame,
                .unwinding = meta.unwinding,
                .mask = meta.mask,
                .fp_mask = meta.fp_mask,
            };
        }

        pub fn rebind(x: Saved, f: *const ssa.Function) bool {
            if (x.cold_split_offset != 0) {
                if (x.cold_split_offset >= x.bytes.len) return false;
                for (x.split_branches) |br| {
                    if (@as(u64, br.disp_off) + 4 > x.bytes.len or br.target_off >= x.bytes.len) return false;
                    if ((br.disp_off < x.cold_split_offset) == (br.target_off < x.cold_split_offset)) return false;
                }
            } else if (x.split_branches.len != 0) {
                return false;
            }
            for (x.refs) |*ref| {
                const ok = switch (ref.*) {
                    inline else => |*p| p.rebind(f),
                };
                if (!ok) return false;
            }
            return true;
        }
    };

    pub fn save(r: *const FunctionCode, size: u32) Saved {
        const code = r.codeBytes();
        if (r.cold_split_offset != 0) {
            assert(r.cold_split_offset < code.len);
        } else {
            assert(r.split_branches.items.len == 0);
        }
        return .{
            .bytes = code,
            .refs = r.refs.items,
            .landings = r.landings.items,
            .split_branches = r.split_branches.items,
            .cold_split_offset = r.cold_split_offset,
            .frame = size,
            .unwinding = saved.Frame.of(&r.unwinding),
            .mask = r.clobber_mask,
            .fp_mask = r.fp_clobber_mask,
        };
    }

    pub fn restore(r: *FunctionCode, x: Saved) void {
        const is_leaf = r.is_leaf;
        r.* = .{
            .bytes = .empty,
            .borrowed_bytes = x.bytes,
            .refs = .fromOwnedSlice(x.refs),
            .landings = .fromOwnedSlice(x.landings),
            .split_branches = .fromOwnedSlice(x.split_branches),
            .cold_split_offset = x.cold_split_offset,
            .frame = x.frame,
            .unwinding = if (x.unwinding) |u| u.unpack() else null,
            .is_leaf = is_leaf,
            .clobber_mask = x.mask,
            .fp_clobber_mask = x.fp_mask,
        };
    }

    fn copyFrom(dst: *FunctionCode, a: Allocator, src: *const FunctionCode, frame: u32) Allocator.Error!void {
        const bytes: Bytes = if (src.bytes.items.len != 0)
            .fromOwnedSlice(try a.dupe(u8, src.bytes.items))
        else
            .empty;
        const refs: ArrayListUnmanaged(Relocation) = if (src.refs.items.len != 0)
            .fromOwnedSlice(try a.dupe(Relocation, src.refs.items))
        else
            .empty;
        const landings: ArrayListUnmanaged(common.Landing) = if (src.landings.items.len != 0)
            .fromOwnedSlice(try a.dupe(common.Landing, src.landings.items))
        else
            .empty;
        const split_branches: ArrayListUnmanaged(SplitBranch) = if (src.split_branches.items.len != 0)
            .fromOwnedSlice(try a.dupe(SplitBranch, src.split_branches.items))
        else
            .empty;
        dst.* = .{
            .bytes = bytes,
            .refs = refs,
            .landings = landings,
            .split_branches = split_branches,
            .cold_split_offset = src.cold_split_offset,
            .frame = frame,
            .unwinding = src.unwinding,
            .is_leaf = dst.is_leaf,
            .clobber_mask = src.clobber_mask,
            .fp_clobber_mask = src.fp_clobber_mask,
        };
    }

    fn summarize(
        r: *const FunctionCode,
        masks: []const u32,
        fp_masks: []const u16,
        full_mask: u32,
        full_fp_mask: u16,
    ) decode.ClobberMasks {
        assert(masks.len == fp_masks.len);
        const full: decode.ClobberMasks = .{ .gp = full_mask, .fp = full_fp_mask };
        const code = r.codeBytes();
        // A return through a landing pad passed the unwinder, which keeps no volatile registers.
        if (code.len == 0 or r.landings.items.len != 0) return full;
        for (r.refs.items) |ref| {
            if (ref == .external) return full;
        }
        var out = decode.clobberMasks(code, r.refs.items, full_mask, full_fp_mask);
        for (r.refs.items) |ref| switch (ref) {
            .call => |p| {
                if (p.callee >= masks.len) return full;
                out.gp |= masks[p.callee];
                out.fp |= fp_masks[p.callee];
            },
            .global => |p| if (p.target == .thread) {
                out.gp |= thread_lost;
            } else {
                out.gp |= @as(u32, 1) << p.rd;
            },
            inline .function, .data => |p| out.gp |= @as(u32, 1) << p.rd,
            .external => unreachable,
        };
        return .{ .gp = out.gp & full_mask, .fp = out.fp & full_fp_mask };
    }
};

const CpuFeatures = @import("../../cpu_features.zig").CpuFeatures;

pub const CompileOpts = struct {
    split_cold: bool = false,
    allow_nonleaf_r15: bool = false,
    build_local_opt: bool = false,
    module: ?*const ssa.Module = null,
};

pub const BuildOptions = struct {
    order_functions: bool = false,
    build_local_opt: bool = false,
    test_force_serial: if (builtin.is_test) bool else void = if (builtin.is_test) false else {},
};

const CompileFn = *const fn (
    Allocator,
    *const ssa.Function,
    CodegenMode,
    CpuFeatures,
    ?[]const u32,
    ?[]const u16,
    CompileOpts,
    *FunctionCode,
    ?*@import("../../ir/explain.zig").Trace,
) CodegenError!u32;
const Batch = struct {
    const scan_chunk_fns: usize = 512;
    const sort_buckets: usize = 2048;
    const small_inst_limit: usize = 256;
    const small_batch_width: usize = 16;
    const worker_scratch_kept: usize = 1 << 20;

    module: *const ssa.Module,
    mode: CodegenMode,
    cpu: CpuFeatures,
    split_cold: bool,
    allow_nonleaf_r15: bool,
    build_local_opt: bool,
    full_abi: u32,
    full_fp_abi: u16,
    masks: ?[]const u32,
    fp_masks: ?[]const u16,
    results: []FunctionCode,
    arenas: []FastArena,
    scratches: []FastArena,
    sorted: []usize,
    lower: CompileFn,
    store: ?*saved.Store,

    fn leaf(f: *const ssa.Function) bool {
        for (f.insts.items(.op)) |op| if (op == .call or op == .call_indirect) return false;
        return true;
    }

    /// What a callee loses is known now. Coldness and profile heat metadata were set upfront.
    fn learn(mask: *u32, fp_mask: *u16, result: *const FunctionCode) void {
        comptime assert(0xffff & frequency.meta_mask == 0);
        mask.* = (mask.* & frequency.meta_mask) | result.clobber_mask;
        fp_mask.* = result.fp_clobber_mask;
    }

    fn heavier(m: *const ssa.Module, i: usize, j: usize) bool {
        return m.functions.items[i].insts.len > m.functions.items[j].insts.len;
    }

    fn emit(self: *const Batch, worker_id: usize, i: usize) void {
        const out_a = self.arenas[worker_id].allocator();
        const f = &self.module.functions.items[i];
        const result = &self.results[i];
        result.clobber_mask = self.full_abi;
        result.fp_clobber_mask = self.full_fp_abi;
        if (f.absent()) {
            result.frame = 0;
            return;
        }
        if (self.store) |store| {
            const flags: u8 = (if (self.split_cold) saved.KeyFlags.split_cold else 0) |
                (if (self.allow_nonleaf_r15) saved.KeyFlags.allow_nonleaf_r15 else 0) |
                (if (self.build_local_opt) saved.KeyFlags.build_local_opt else 0);
            const found = store.takeWithFlags(out_a, i, f, self.masks, self.fp_masks, flags, result) catch |err| {
                result.frame = err;
                return;
            };
            if (found) return;
        }
        // Lower into a per-worker scratch arena reset after each miss so per-function SSA/regalloc
        // temporaries and growing output buffers never accumulate across the module.
        const scratch = &self.scratches[worker_id];
        defer scratch.reset(worker_scratch_kept);
        var tmp_result: FunctionCode = .{
            .is_leaf = result.is_leaf,
            .clobber_mask = self.full_abi,
            .fp_clobber_mask = self.full_fp_abi,
        };
        tmp_result.frame = self.lower(
            scratch.allocator(),
            f,
            self.mode,
            self.cpu,
            self.masks,
            self.fp_masks,
            .{
                .split_cold = self.split_cold,
                .allow_nonleaf_r15 = self.allow_nonleaf_r15,
                .build_local_opt = self.build_local_opt,
                .module = self.module,
            },
            &tmp_result,
            @import("../../ir/explain.zig").Trace.get(self.module, i),
        );
        // Windows raises structured exceptions, for which nothing writes tables yet.
        if (tmp_result.landings.items.len != 0 and (self.module.personality == null or self.mode != .native)) {
            tmp_result.frame = if (tmp_result.frame) |_| error.NoUnwindTables else |err| err;
        }
        const frame = tmp_result.frame catch |err| {
            result.frame = err;
            return;
        };
        if (f.machine == null and f.convention == .system) {
            if (self.masks) |masks| {
                const learned = tmp_result.summarize(masks, self.fp_masks.?, self.full_abi, self.full_fp_abi);
                tmp_result.clobber_mask = learned.gp;
                tmp_result.fp_clobber_mask = learned.fp;
            }
        }
        result.copyFrom(out_a, &tmp_result, frame) catch |err| {
            result.frame = err;
        };
    }

    fn dispatch(self: *Batch, team: ?*work_pool.WorkPool, jobs: []usize) void {
        if (jobs.len == 0) return;
        const pool = team orelse {
            for (jobs) |i| self.emit(0, i);
            return;
        };
        if (jobs.len < 16) {
            for (jobs) |i| self.emit(0, i);
            return;
        }
        const sorted: []const usize, const small: usize = if (jobs.len < 64)
            .{ jobs, jobs.len }
        else blk: {
            // Counting-sort by instruction length descending into `self.sorted[0..jobs.len]` in O(N),
            // claiming heavy jobs one at a time and small jobs in batches to avoid atomic contention.
            var ends: [sort_buckets + 1]usize = @splat(0);
            for (jobs) |i| ends[@min(sort_buckets, self.module.functions.items[i].insts.len)] += 1;
            const large = ends[sort_buckets];
            var k: usize = sort_buckets;
            while (k > 0) {
                k -= 1;
                ends[k] += ends[k + 1];
            }
            const dst = self.sorted[0..jobs.len];
            const small_pos = ends[small_inst_limit];
            for (jobs) |i| {
                const end = &ends[@min(sort_buckets, self.module.functions.items[i].insts.len)];
                end.* -= 1;
                dst[end.*] = i;
            }
            if (large > 1) mem.sortUnstable(usize, dst[0..large], self.module, heavier);
            break :blk .{ dst, small_pos };
        };

        const Driver = struct {
            cursor: std.atomic.Value(usize) align(128) = .init(0),
            batch: *const Batch,
            jobs: []const usize,
            small: usize,

            fn drive(d: *@This(), _: usize, wc: *work_pool.WorkerCtx) void {
                const funcs = d.batch.module.functions.items;
                var width: usize = 1;
                // Terminates once cursor advances past `jobs.len`; `width >= 1` guarantees strict progress.
                while (true) {
                    const start = d.cursor.fetchAdd(width, .monotonic);
                    if (start >= d.jobs.len) break;
                    const stop = @min(start + width, d.jobs.len);
                    for (start..stop) |idx| {
                        if (idx + 1 < stop) {
                            const next = &funcs[d.jobs[idx + 1]];
                            if (next.insts.len != 0) {
                                @prefetch(next.insts.items(.op).ptr, .{ .locality = 3, .rw = .read });
                            }
                        }
                        d.batch.emit(wc.worker_id, d.jobs[idx]);
                    }
                    if (stop >= d.small) width = small_batch_width;
                }
            }
        };
        var driver: Driver = .{ .batch = self, .jobs = sorted, .small = small };
        pool.parallelFor(pool.threadCount(), &driver, Driver.drive);
    }

    fn callers(
        self: *Batch,
        a: Allocator,
        team: ?*work_pool.WorkPool,
        order: []usize,
        masks: []u32,
        fp_masks: []u16,
    ) CodegenError!void {
        assert(order.len == self.results.len);
        assert(masks.len == self.results.len);
        assert(fp_masks.len == self.results.len);
        // Propagate transitive GP and FP masks bottom-up in deterministic dependency waves.
        // Every wave's jobs are mutually independent, so parallel and serial builds learn identical masks.
        var scratch_arena = heap.ArenaAllocator.init(a);
        defer scratch_arena.deinit();
        const scratch = scratch_arena.allocator();
        const count = order.len;
        assert(count <= math.maxInt(ssa.FnId));
        const Edge = struct { caller: ssa.FnId, callee: ssa.FnId };
        const remaining = try scratch.alloc(usize, count);
        @memset(remaining, 0);
        const caller_counts = try scratch.alloc(usize, count);
        @memset(caller_counts, 0);

        var total_edges: usize = 0;
        var caller_ids: []ssa.FnId = &.{};
        const offsets = try scratch.alloc(usize, count + 1);

        if (team) |pool| {
            const lanes = pool.threadCount();
            const lane_arenas = try scratch.alloc(heap.ArenaAllocator, lanes);
            for (lane_arenas) |*arena| arena.* = .init(general);
            defer for (lane_arenas) |*arena| arena.deinit();
            const lane_edges = try scratch.alloc(ArrayListUnmanaged(Edge), lanes);
            @memset(lane_edges, .empty);
            const lane_oom = try scratch.alloc(bool, lanes);
            @memset(lane_oom, false);

            const Collect = struct {
                module: *const ssa.Module,
                results: []const FunctionCode,
                masks: []u32,
                fp_masks: []u16,
                remaining: []usize,
                arenas: []heap.ArenaAllocator,
                edges: []ArrayListUnmanaged(Edge),
                oom: []bool,

                fn run(ctx: *const @This(), lane: usize, _: *work_pool.WorkerCtx) void {
                    const n = ctx.edges.len;
                    const lo = ctx.results.len * lane / n;
                    const hi = ctx.results.len * (lane + 1) / n;
                    const la = ctx.arenas[lane].allocator();
                    const list = &ctx.edges[lane];
                    for (lo..hi) |i| {
                        const result = &ctx.results[i];
                        if (result.is_leaf) {
                            learn(&ctx.masks[i], &ctx.fp_masks[i], result);
                            continue;
                        }
                        const f = &ctx.module.functions.items[i];
                        var deg: usize = 0;
                        for (f.insts.items(.op), f.insts.items(.aux)) |op, target| {
                            if (op != .call or target >= ctx.results.len) continue;
                            if (ctx.results[target].is_leaf) continue;
                            list.append(la, .{ .caller = @intCast(i), .callee = target }) catch {
                                ctx.oom[lane] = true;
                                return;
                            };
                            deg += 1;
                        }
                        ctx.remaining[i] = deg;
                    }
                }
            };
            const cctx: Collect = .{
                .module = self.module,
                .results = self.results,
                .masks = masks,
                .fp_masks = fp_masks,
                .remaining = remaining,
                .arenas = lane_arenas,
                .edges = lane_edges,
                .oom = lane_oom,
            };
            pool.parallelFor(lanes, &cctx, Collect.run);
            for (lane_oom) |failed| if (failed) return error.OutOfMemory;
            for (lane_edges) |list| {
                total_edges += list.items.len;
                for (list.items) |e| caller_counts[e.callee] += 1;
            }
            var sum: usize = 0;
            for (0..count) |i| {
                offsets[i] = sum;
                sum += caller_counts[i];
            }
            offsets[count] = sum;
            assert(sum == total_edges);
            caller_ids = try scratch.alloc(ssa.FnId, total_edges);
            const write_pos = try scratch.dupe(usize, offsets[0..count]);
            for (lane_edges) |list| {
                for (list.items) |e| {
                    caller_ids[write_pos[e.callee]] = e.caller;
                    write_pos[e.callee] += 1;
                }
            }
        } else {
            var edges: ArrayListUnmanaged(Edge) = .empty;
            for (self.results, 0..) |*result, i| {
                if (result.is_leaf) {
                    learn(&masks[i], &fp_masks[i], result);
                    continue;
                }
                const f = &self.module.functions.items[i];
                var deg: usize = 0;
                for (f.insts.items(.op), f.insts.items(.aux)) |op, target| {
                    if (op != .call or target >= count) continue;
                    if (self.results[target].is_leaf) continue;
                    try edges.append(scratch, .{ .caller = @intCast(i), .callee = target });
                    caller_counts[target] += 1;
                    deg += 1;
                }
                remaining[i] = deg;
            }
            total_edges = edges.items.len;
            var sum: usize = 0;
            for (0..count) |i| {
                offsets[i] = sum;
                sum += caller_counts[i];
            }
            offsets[count] = sum;
            assert(sum == total_edges);
            caller_ids = try scratch.alloc(ssa.FnId, total_edges);
            const write_pos = try scratch.dupe(usize, offsets[0..count]);
            for (edges.items) |e| {
                caller_ids[write_pos[e.callee]] = e.caller;
                write_pos[e.callee] += 1;
            }
        }

        var non_leaves: usize = 0;
        var end: usize = 0;
        for (self.results, remaining, 0..) |*result, rem, i| {
            if (result.is_leaf) continue;
            non_leaves += 1;
            if (rem == 0) {
                assert(end < order.len);
                order[end] = i;
                end += 1;
            }
        }
        var start: usize = 0;
        while (start < end) {
            const jobs = order[start..end];
            self.dispatch(team, jobs);
            start = end;
            for (jobs) |i| {
                learn(&masks[i], &fp_masks[i], &self.results[i]);
                for (caller_ids[offsets[i]..offsets[i + 1]]) |caller| {
                    assert(remaining[caller] > 0);
                    remaining[caller] -= 1;
                    if (remaining[caller] == 0) {
                        assert(end < order.len);
                        order[end] = caller;
                        end += 1;
                    }
                }
            }
        }
        // Remaining functions are recursive or transitively call a cycle.
        // Their initial full masks are already the conservative fixed point.
        for (remaining, 0..) |rem, i| {
            if (rem == 0) continue;
            assert(end < order.len);
            order[end] = i;
            end += 1;
        }
        assert(end == non_leaves);
        self.dispatch(team, order[start..end]);
    }
};

/// Makes the references to what the module itself defines direct: `mov rd, [rip + slot]` becomes a `lea`, and
/// `call/jmp [rip + slot]` a direct call/jmp with a prefix that preserves the 6-byte instruction length.
fn settle(out: *CompiledModule, a: Allocator, settled: common.Settled) CodegenError!void {
    var kept: usize = 0;
    for (out.extern_patches.items) |p| {
        const place = settled.places[p.sym_id];
        if (place == .import) {
            out.extern_patches.items[kept] = p;
            out.extern_patches.items[kept].sym_id = place.import;
            kept += 1;
            continue;
        }
        if (p.word_idx < 2 or p.word_idx + 4 > out.bytes.items.len) return error.UnsupportedOp;
        const tail = out.bytes.items[p.word_idx - 2 ..][0..2];
        const called = tail[0] == 0xFF and tail[1] == 0x15;
        const jumped = tail[0] == 0xFF and tail[1] == 0x25;
        if (called or jumped) {
            tail.* = .{ 0x67, if (called) 0xE8 else 0xE9 };
        } else if (p.word_idx >= 3 and
            (out.bytes.items[p.word_idx - 3] & 0xfb) == 0x48 and
            tail[0] == 0x8b and (tail[1] & 0xc7) == 0x05)
        {
            tail[0] = 0x8D;
        } else return error.UnsupportedOp;
        switch (place) {
            .import => unreachable,
            .code => |at| patch(&out.bytes, p.word_idx + 4, at) catch return error.RipOutOfRange,
            .global => |at| try out.global_patches.append(a, .{
                .word_idx = p.word_idx,
                .target = .{ .global = at },
                .rd = p.rd,
            }),
        }
    }
    out.extern_patches.items.len = kept;
}

pub fn compile(
    a: Allocator,
    m: *const ssa.Module,
    mode: CodegenMode,
    cpu: CpuFeatures,
    lower: CompileFn,
    store: ?*saved.Store,
) CodegenError!CompiledModule {
    return compileImpl(true, a, m, mode, cpu, lower, store, .{});
}

pub fn compileWithLayout(
    a: Allocator,
    m: *const ssa.Module,
    mode: CodegenMode,
    cpu: CpuFeatures,
    lower: CompileFn,
    store: ?*saved.Store,
    order_functions: bool,
) CodegenError!CompiledModule {
    return compileImpl(true, a, m, mode, cpu, lower, store, .{ .order_functions = order_functions });
}

pub fn compileWithOptions(
    a: Allocator,
    m: *const ssa.Module,
    mode: CodegenMode,
    cpu: CpuFeatures,
    lower: CompileFn,
    store: ?*saved.Store,
    options: BuildOptions,
) CodegenError!CompiledModule {
    return compileImpl(true, a, m, mode, cpu, lower, store, options);
}

pub fn compileFullAbi(
    a: Allocator,
    m: *const ssa.Module,
    mode: CodegenMode,
    lower: CompileFn,
) CodegenError!CompiledModule {
    return compileImpl(false, a, m, mode, .{}, lower, null, .{});
}

fn compileImpl(
    comptime ipra: bool,
    a: Allocator,
    m: *const ssa.Module,
    mode: CodegenMode,
    cpu: CpuFeatures,
    lower: CompileFn,
    store: ?*saved.Store,
    options: BuildOptions,
) CodegenError!CompiledModule {
    const order_functions = options.order_functions;
    const build_local_opt = options.build_local_opt and !mode.isSfi();
    var out: CompiledModule = .{};
    errdefer out.deinit(a);
    out.owned_globals = try a.dupe(u8, m.globals.items);
    out.globals = out.owned_globals;
    out.globals_alignment = m.globals_alignment;
    out.threads = try m.threads.dupe(a);
    out.sections = try ssa.Section.dupe(m.sections.items, a);
    try out.extern_syms.ensureTotalCapacity(a, m.extern_syms.items.len);
    for (m.extern_syms.items) |name| out.extern_syms.appendAssumeCapacity(try a.dupe(u8, name));
    const count = m.functions.items.len;
    try out.fn_byte_offsets.ensureTotalCapacity(a, count);
    try out.fn_byte_lens.ensureTotalCapacity(a, count);
    try out.fn_frame_sizes.ensureTotalCapacity(a, count);
    const parallel = (!builtin.is_test or !options.test_force_serial) and count >= 16;
    const lease = if (parallel) work_pool.acquireSharedPool() catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.WorkerPoolUnavailable,
    } else null;
    defer if (lease) |owned| owned.release();
    const team = if (lease) |owned| owned.pool else null;
    const lanes = if (team) |pool| pool.threadCount() else 1;

    var layout_arena = heap.ArenaAllocator.init(a);
    defer layout_arena.deinit();
    const layout_alloc = layout_arena.allocator();

    const results = try layout_alloc.alloc(FunctionCode, count);
    // Back worker output and per-miss scratch with `general` even on serial builds so
    // `reset`/`deinit` always reclaim memory when the caller passes an `ArenaAllocator`.
    const workers = try layout_alloc.alloc(FastArena, lanes);
    for (workers) |*arena| arena.* = .init(general);
    defer for (workers) |*arena| arena.deinit();
    const scratches = try layout_alloc.alloc(FastArena, lanes);
    for (scratches) |*arena| arena.* = .init(general);
    var scratches_alive = true;
    defer if (scratches_alive) for (scratches) |*arena| arena.deinit();

    const split_cold = order_functions and !mode.isSfi();
    const full_abi = fullCallerSaved(mode);
    const full_fp_abi = fullFpCallerSaved(mode);
    const masks = if (ipra and !mode.isSfi() and count != 0) try layout_alloc.alloc(u32, count) else null;
    const fp_masks = if (masks != null) try layout_alloc.alloc(u16, count) else null;
    var any_profile = false;
    if (masks != null) {
        for (m.functions.items) |*f| {
            if (f.profile_count != 0) {
                any_profile = true;
                break;
            }
        }
    }

    // Single fused parallel pre-scan initializing `results`, `masks`, `fp_masks`, `is_leaf`, and `has_sfi`.
    var has_sfi = false;
    const check_sfi = !mode.isSfi();
    const check_leaf = masks != null;
    if (count != 0) {
        if (team) |pool| {
            const n_chunks = count / Batch.scan_chunk_fns + @intFromBool(count % Batch.scan_chunk_fns != 0);
            var lane_sfi: [64]bool = @splat(false);
            const PreScan = struct {
                funcs: []const ssa.Function,
                results: []FunctionCode,
                masks: ?[]u32,
                fp_masks: ?[]u16,
                full_abi: u32,
                full_fp_abi: u16,
                any_profile: bool,
                check_sfi: bool,
                check_leaf: bool,
                lane_sfi: *[64]bool,

                fn run(ctx: *const @This(), chunk: usize, wc: *work_pool.WorkerCtx) void {
                    const lo = chunk * Batch.scan_chunk_fns;
                    const hi = @min(lo + Batch.scan_chunk_fns, ctx.funcs.len);
                    var found_sfi = ctx.lane_sfi[wc.worker_id];
                    for (lo..hi) |i| {
                        const f = &ctx.funcs[i];
                        var is_leaf = true;
                        if (ctx.check_sfi or ctx.check_leaf) {
                            for (f.insts.items(.op)) |op| {
                                switch (op) {
                                    .call, .call_indirect => {
                                        is_leaf = false;
                                        if (!ctx.check_sfi or found_sfi) break;
                                    },
                                    .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => {
                                        found_sfi = true;
                                        if (!ctx.check_leaf or !is_leaf) break;
                                    },
                                    else => {},
                                }
                            }
                        }
                        ctx.results[i] = .{ .is_leaf = if (ctx.check_leaf) is_leaf else true };
                        if (ctx.masks) |table| {
                            table[i] = ctx.full_abi | frequency.encodeMaskMeta(
                                ctx.any_profile,
                                f.profile_count,
                                f.attrs.cold or f.attrs.noreturn_,
                            );
                            ctx.fp_masks.?[i] = ctx.full_fp_abi;
                        }
                    }
                    if (found_sfi) ctx.lane_sfi[wc.worker_id] = true;
                }
            };
            const pctx: PreScan = .{
                .funcs = m.functions.items,
                .results = results,
                .masks = masks,
                .fp_masks = fp_masks,
                .full_abi = full_abi,
                .full_fp_abi = full_fp_abi,
                .any_profile = any_profile,
                .check_sfi = check_sfi,
                .check_leaf = check_leaf,
                .lane_sfi = &lane_sfi,
            };
            pool.parallelFor(n_chunks, &pctx, PreScan.run);
            for (lane_sfi[0..lanes]) |yes| {
                if (yes) {
                    has_sfi = true;
                    break;
                }
            }
        } else {
            for (m.functions.items, results, 0..) |*f, *r, i| {
                var is_leaf = true;
                if (check_sfi or check_leaf) {
                    for (f.insts.items(.op)) |op| {
                        switch (op) {
                            .call, .call_indirect => {
                                is_leaf = false;
                                if (!check_sfi or has_sfi) break;
                            },
                            .sfi_load8, .sfi_load64, .sfi_store8, .sfi_store64 => {
                                has_sfi = true;
                                if (!check_leaf or !is_leaf) break;
                            },
                            else => {},
                        }
                    }
                }
                r.* = .{ .is_leaf = if (check_leaf) is_leaf else true };
                if (masks) |table| {
                    table[i] = full_abi | frequency.encodeMaskMeta(
                        any_profile,
                        f.profile_count,
                        f.attrs.cold or f.attrs.noreturn_,
                    );
                    fp_masks.?[i] = full_fp_abi;
                }
            }
        }
    }
    const allow_nonleaf_r15 = check_sfi and !has_sfi;

    const order = try layout_alloc.alloc(usize, count);
    const sorted = try layout_alloc.alloc(usize, count);
    var batch: Batch = .{
        .store = store,
        .module = m,
        .mode = mode,
        .cpu = cpu,
        .split_cold = split_cold,
        .allow_nonleaf_r15 = allow_nonleaf_r15,
        .build_local_opt = build_local_opt,
        .full_abi = full_abi,
        .full_fp_abi = full_fp_abi,
        .masks = masks,
        .fp_masks = fp_masks,
        .results = results,
        .arenas = workers,
        .scratches = scratches,
        .sorted = sorted,
        .lower = lower,
    };
    var first: usize = 0;
    for (results, 0..) |*r, i| {
        if (masks == null or r.is_leaf) {
            order[first] = i;
            first += 1;
        }
    }
    batch.dispatch(team, order[0..first]);
    if (masks) |table| try batch.callers(a, team, order, table, fp_masks.?);
    for (scratches) |*arena| arena.deinit();
    scratches_alive = false;

    // Worker completion order cannot change layout or error precedence.
    for (results) |*result| {
        out.fn_frame_sizes.appendAssumeCapacity(try result.frame);
        const full_len = math.cast(u32, result.codeBytes().len) orelse return error.BranchOutOfRange;
        if (split_cold and result.cold_split_offset != 0) {
            assert(result.cold_split_offset < full_len);
            out.fn_byte_lens.appendAssumeCapacity(result.cold_split_offset);
        } else {
            assert(result.cold_split_offset == 0);
            out.fn_byte_lens.appendAssumeCapacity(full_len);
        }
    }
    const layout_order = if (order_functions and !mode.isSfi() and count > 2)
        try fn_layout.order(layout_alloc, m, out.fn_byte_lens.items)
    else blk: {
        const seq = try layout_alloc.alloc(u32, count);
        for (seq, 0..) |*slot, i| slot.* = @intCast(i);
        break :blk seq;
    };
    out.fn_byte_offsets.items.len = count;
    var total: u32 = 0;
    var any_machine = false;
    var has_asm_cfi = false;
    var unwind_reserve: usize = 128;
    for (layout_order) |id| {
        const hot_len = out.fn_byte_lens.items[id];
        const f = &m.functions.items[id];
        if (f.machine) |x| {
            any_machine = true;
            if (x.cfi.len != 0) {
                has_asm_cfi = true;
                unwind_reserve +|= x.cfi.len *| 64;
            }
            total = math.cast(u32, mem.alignForward(u64, total, x.alignment)) orelse return error.BranchOutOfRange;
        } else if (!mode.isSfi() and hot_len != 0) {
            total = math.cast(u32, mem.alignForward(u64, total, 16)) orelse return error.BranchOutOfRange;
        }
        out.fn_byte_offsets.items[id] = total;
        total = math.add(u32, total, hot_len) catch return error.BranchOutOfRange;
        const result = &results[id];
        if (result.unwinding != null) {
            unwind_reserve +|= 64 +| (result.landings.items.len *| 16);
        }
    }
    const cold_offsets = try layout_alloc.alloc(u32, count);
    @memset(cold_offsets, 0);
    var cold_split_count: usize = 0;
    if (split_cold) {
        for (layout_order) |id| {
            const result = &results[id];
            if (result.cold_split_offset == 0) continue;
            const full_len: u32 = @intCast(result.codeBytes().len);
            assert(result.cold_split_offset < full_len);
            const cold_len = full_len - result.cold_split_offset;
            if (cold_split_count == 0) {
                total = math.cast(u32, mem.alignForward(u64, total, 16)) orelse return error.BranchOutOfRange;
                out.cold_code_offset = total;
            }
            cold_offsets[id] = total;
            total = math.add(u32, total, cold_len) catch return error.BranchOutOfRange;
            cold_split_count += 1;
            if (result.unwinding != null) unwind_reserve +|= 64;
        }
    }
    if (store) |s| try s.capture(results);

    const data_start = mem.alignForward(usize, total, m.rodata_alignment);
    out.code_len = math.cast(u32, data_start) orelse return error.BranchOutOfRange;
    if (m.rodata.items.len > math.maxInt(usize) - data_start) return error.RipOutOfRange;
    const image_len = data_start + m.rodata.items.len;
    const needs_unwind = (m.personality != null or has_asm_cfi) and mode == .native and count != 0;
    // Capacity hint only so `tables.write` avoids reallocating `out.bytes`; falls back cleanly if huge.
    const reserve_len = if (needs_unwind)
        (math.add(usize, image_len, unwind_reserve) catch image_len)
    else
        image_len;
    try out.bytes.ensureTotalCapacity(a, reserve_len);
    out.bytes.items.len = image_len;
    @memset(out.bytes.items[total..data_start], 0x90);
    @memcpy(out.bytes.items[data_start..][0..m.rodata.items.len], m.rodata.items);

    const slot_ends = try layout_alloc.alloc(u32, count);
    const hot_end: u32 = if (cold_split_count != 0) out.cold_code_offset else out.code_len;
    for (layout_order, 0..) |id, pos| {
        slot_ends[id] = if (pos + 1 < layout_order.len)
            out.fn_byte_offsets.items[layout_order[pos + 1]]
        else
            hot_end;
    }

    if (any_machine) {
        for (layout_order) |id| {
            const f = &m.functions.items[id];
            const machine = f.machine orelse continue;
            assert(results[id].cold_split_offset == 0);
            const base = out.fn_byte_offsets.items[id];
            for (machine.fields) |field| {
                var p = field;
                if (!p.data) p.at = math.add(u32, base, p.at) catch return error.RipOutOfRange;
                if (p.target == .code) {
                    p.target.code = math.add(u32, base, p.target.code) catch return error.RipOutOfRange;
                }
                if (p.target == .symbol and p.target.symbol >= out.extern_syms.items.len) return error.UnsupportedOp;
                try out.fields.append(a, p);
            }
        }
    }

    if (count != 0) {
        const lane_globals = try layout_alloc.alloc(ArrayListUnmanaged(common.GlobalPatch), lanes);
        @memset(lane_globals, .empty);
        const lane_externs = try layout_alloc.alloc(ArrayListUnmanaged(common.ExternPatch), lanes);
        @memset(lane_externs, .empty);
        const lane_errors = try layout_alloc.alloc(?CodegenError, lanes);
        @memset(lane_errors, null);

        const Merge = struct {
            results: []const FunctionCode,
            offsets: []const u32,
            hot_lens: []const u32,
            slot_ends: []const u32,
            cold_offsets: []const u32,
            bytes: []u8,
            code_len: u32,
            rodata_len: usize,
            extern_sym_count: usize,
            arenas: []FastArena,
            globals: []ArrayListUnmanaged(common.GlobalPatch),
            externs: []ArrayListUnmanaged(common.ExternPatch),
            errors: []?CodegenError,

            fn copy(ctx: *const @This(), lane: usize) CodegenError!void {
                const n = ctx.errors.len;
                const lo = ctx.results.len * lane / n;
                const hi = ctx.results.len * (lane + 1) / n;
                const la = ctx.arenas[lane].allocator();
                const globals = &ctx.globals[lane];
                const externs = &ctx.externs[lane];
                for (lo..hi) |id| {
                    const result = &ctx.results[id];
                    const code = result.codeBytes();
                    const base = ctx.offsets[id];
                    const hot_len = ctx.hot_lens[id];
                    const end = ctx.slot_ends[id];
                    assert(base + hot_len <= end);
                    @memcpy(ctx.bytes[base..][0..hot_len], code[0..hot_len]);
                    @memset(ctx.bytes[base + hot_len .. end], 0x90);
                    const split = result.cold_split_offset;
                    var cold_base: u32 = 0;
                    var cold_len: u32 = 0;
                    if (split != 0) {
                        cold_base = ctx.cold_offsets[id];
                        cold_len = @as(u32, @intCast(code.len)) - split;
                        @memcpy(ctx.bytes[cold_base..][0..cold_len], code[split..]);
                        for (result.split_branches.items) |br| {
                            assert((br.disp_off < split) != (br.target_off < split));
                            const final_disp = if (br.disp_off < split)
                                base + br.disp_off
                            else
                                cold_base + (br.disp_off - split);
                            const final_target = if (br.target_off < split)
                                base + br.target_off
                            else
                                cold_base + (br.target_off - split);
                            try patchSlice(ctx.bytes, @as(usize, final_disp) + 4, final_target);
                        }
                    }
                    for (result.refs.items) |ref| {
                        switch (ref) {
                            .global => |orig| {
                                var p = orig;
                                p.word_idx = if (split != 0 and p.word_idx >= split)
                                    cold_base + (p.word_idx - split)
                                else
                                    base + p.word_idx;
                                try globals.append(la, p);
                            },
                            .external => |orig| {
                                if (orig.sym_id >= ctx.extern_sym_count) return error.UnsupportedOp;
                                var p = orig;
                                p.word_idx = if (split != 0 and p.word_idx >= split)
                                    cold_base + (p.word_idx - split)
                                else
                                    base + p.word_idx;
                                try externs.append(la, p);
                            },
                            .call => |p| {
                                if (p.callee >= ctx.results.len) return error.UnsupportedOp;
                                const word_idx: u32 = if (split != 0 and p.word_idx >= split) blk: {
                                    const off = p.word_idx - split;
                                    if (@as(u64, off) + 4 > cold_len) return error.BranchOutOfRange;
                                    break :blk cold_base + off;
                                } else blk: {
                                    if (@as(u64, p.word_idx) + 4 > hot_len) return error.BranchOutOfRange;
                                    break :blk base + p.word_idx;
                                };
                                try patchSlice(ctx.bytes, @as(usize, word_idx) + 4, ctx.offsets[p.callee]);
                            },
                            .function => |p| {
                                if (p.target_fn >= ctx.results.len) return error.UnsupportedOp;
                                const word_idx: u32 = if (split != 0 and p.word_idx >= split) blk: {
                                    const off = p.word_idx - split;
                                    if (@as(u64, off) + 4 > cold_len) return error.RipOutOfRange;
                                    break :blk cold_base + off;
                                } else blk: {
                                    if (@as(u64, p.word_idx) + 4 > hot_len) return error.RipOutOfRange;
                                    break :blk base + p.word_idx;
                                };
                                patchSlice(ctx.bytes, @as(usize, word_idx) + 4, ctx.offsets[p.target_fn]) catch
                                    return error.RipOutOfRange;
                            },
                            .data => |p| {
                                if (p.rodata_offset > ctx.rodata_len) return error.RipOutOfRange;
                                const word_idx: u32 = if (split != 0 and p.word_idx >= split) blk: {
                                    const off = p.word_idx - split;
                                    if (@as(u64, off) + 4 > cold_len) return error.RipOutOfRange;
                                    break :blk cold_base + off;
                                } else blk: {
                                    if (@as(u64, p.word_idx) + 4 > hot_len) return error.RipOutOfRange;
                                    break :blk base + p.word_idx;
                                };
                                patchSlice(
                                    ctx.bytes,
                                    @as(usize, word_idx) + 4,
                                    @as(usize, ctx.code_len) + p.rodata_offset,
                                ) catch return error.RipOutOfRange;
                            },
                        }
                    }
                }
            }

            fn run(ctx: *const @This(), lane: usize, _: *work_pool.WorkerCtx) void {
                ctx.copy(lane) catch |err| {
                    ctx.errors[lane] = err;
                };
            }
        };
        const merge: Merge = .{
            .results = results,
            .offsets = out.fn_byte_offsets.items,
            .hot_lens = out.fn_byte_lens.items,
            .slot_ends = slot_ends,
            .cold_offsets = cold_offsets,
            .bytes = out.bytes.items,
            .code_len = out.code_len,
            .rodata_len = m.rodata.items.len,
            .extern_sym_count = out.extern_syms.items.len,
            .arenas = workers,
            .globals = lane_globals,
            .externs = lane_externs,
            .errors = lane_errors,
        };
        if (team) |pool| {
            pool.parallelFor(lanes, &merge, Merge.run);
        } else {
            merge.run(0, undefined);
        }
        for (lane_errors) |maybe_err| if (maybe_err) |err| return err;
        var total_globals: usize = 0;
        var total_externs: usize = 0;
        for (lane_globals, lane_externs) |g, e| {
            total_globals += g.items.len;
            total_externs += e.items.len;
        }
        try out.global_patches.ensureTotalCapacity(a, total_globals);
        for (lane_globals) |g| out.global_patches.appendSliceAssumeCapacity(g.items);
        try out.extern_patches.ensureTotalCapacity(a, total_externs);
        for (lane_externs) |e| out.extern_patches.appendSliceAssumeCapacity(e.items);
    }

    const pointers = try a.alloc(common.DataPointer, m.data_pointers.items.len);
    out.data_pointers = pointers;
    for (pointers, m.data_pointers.items) |*to, from| to.* = .{ .at = from.at, .target = switch (from.target) {
        .rodata => |offset| .{ .image = math.add(u32, out.code_len, offset) catch return error.RipOutOfRange },
        .global => |offset| .{ .global = offset },
        .external => |place| .{ .external = place },
        .function => |id| .{ .image = if (id < count) out.fn_byte_offsets.items[id] else return error.UnsupportedOp },
    } };
    if (m.definitions.items.len != 0) {
        const settled = try common.Settled.init(a, m.definitions.items, &out.extern_syms, out.fn_byte_offsets.items);
        defer a.free(settled.places);
        settled.pointers(pointers);
        for (out.fields.items) |*p| {
            if (p.target == .symbol) {
                p.target = switch (settled.places[p.target.symbol]) {
                    .import => |i| .{ .symbol = i },
                    .code => |at| .{ .code = at },
                    .global => |at| .{ .global = at },
                };
            }
        }
        try settle(&out, a, settled);
    }
    // Vtable entries hold signed offsets relative to the slot itself.
    const rodata = out.bytes.items[out.code_len..];
    for (m.vtable_entries.items) |slot| {
        if (slot.callee >= count or slot.rodata_offset > rodata.len or rodata.len - slot.rodata_offset < 4) {
            return error.UnsupportedOp;
        }
        const delta = @as(i64, out.fn_byte_offsets.items[slot.callee]) - out.code_len - slot.rodata_offset;
        mem.writeInt(
            i32,
            rodata[slot.rodata_offset..][0..4],
            math.cast(i32, delta) orelse return error.RipOutOfRange,
            .little,
        );
    }
    if (needs_unwind) {
        const personality_off: ?u32 = if (m.personality) |id| blk: {
            if (id >= count) return error.UnsupportedOp;
            break :blk out.fn_byte_offsets.items[id];
        } else null;
        var list: std.ArrayList(tables.Function) = try .initCapacity(a, count + cold_split_count);
        defer list.deinit(a);
        for (layout_order) |fn_id| {
            const start = out.fn_byte_offsets.items[fn_id];
            const len = out.fn_byte_lens.items[fn_id];
            if (len == 0) continue;
            if (m.functions.items[fn_id].machine) |machine| {
                if (machine.cfi.len != 0) {
                    tables.appendRaw(a, &list, start, len, machine.cfi) catch |err| return switch (err) {
                        error.InvalidLanding => error.WrongAllocation,
                        else => |e| e,
                    };
                    continue;
                }
            }
            const split = results[fn_id].cold_split_offset;
            const all_landings = results[fn_id].landings.items;
            var hot_landings = all_landings;
            if (split != 0) {
                var hot_n: usize = 0;
                while (hot_n < all_landings.len and all_landings[hot_n].returns <= split) : (hot_n += 1) {
                    assert(all_landings[hot_n].pad < split);
                }
                hot_landings = all_landings[0..hot_n];
            }
            if (has_asm_cfi) {
                try list.append(a, .{
                    .start = start,
                    .end = start + len,
                    .frame = if (results[fn_id].unwinding) |*frame| frame else null,
                    .landings = hot_landings,
                });
            } else {
                list.appendAssumeCapacity(.{
                    .start = start,
                    .end = start + len,
                    .frame = if (results[fn_id].unwinding) |*frame| frame else null,
                    .landings = hot_landings,
                });
            }
        }
        if (cold_split_count != 0) {
            for (layout_order) |fn_id| {
                const split = results[fn_id].cold_split_offset;
                if (split == 0) continue;
                const frame = if (results[fn_id].unwinding) |*f| f else {
                    assert(results[fn_id].landings.items.len == 0);
                    continue;
                };
                const cold_start = cold_offsets[fn_id];
                const cold_len = @as(u32, @intCast(results[fn_id].codeBytes().len)) - split;
                const all_landings = results[fn_id].landings.items;
                var first_cold: usize = 0;
                while (first_cold < all_landings.len and
                    all_landings[first_cold].returns <= split) : (first_cold += 1)
                {}
                var cold_landings: []const common.Landing = &.{};
                if (first_cold < all_landings.len) {
                    const shifted = try layout_alloc.alloc(common.Landing, all_landings.len - first_cold);
                    for (all_landings[first_cold..], shifted) |l, *dst| {
                        assert(l.returns > split);
                        assert(l.pad > split);
                        dst.* = .{ .returns = l.returns - split, .pad = l.pad - split, .catches = l.catches };
                    }
                    cold_landings = shifted;
                }
                if (has_asm_cfi) {
                    try list.append(a, .{
                        .start = cold_start,
                        .end = cold_start + cold_len,
                        .frame = frame,
                        .landings = cold_landings,
                    });
                } else {
                    list.appendAssumeCapacity(.{
                        .start = cold_start,
                        .end = cold_start + cold_len,
                        .frame = frame,
                        .landings = cold_landings,
                    });
                }
            }
        }
        if (std.debug.runtime_safety) {
            for (1..list.items.len) |k| {
                assert(list.items[k].start >= list.items[k - 1].end);
                assert(list.items[k].end > list.items[k].start);
            }
        }
        if (list.items.len != 0) {
            out.unwind = tables.write(a, &out.bytes, 0, .x86_64, personality_off, list.items) catch |err|
                return switch (err) {
                    error.InvalidLanding => error.WrongAllocation,
                    else => |e| e,
                };
        }
    }
    return out;
}

test "x86 native store callers survive private leaf edits and invalidate on clobber changes" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const root = try dir.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(root);
    const Case = struct { sum: bool = false, value: u64 = 42, hits: usize };
    // Serial (2 functions): private constant edit reuses caller; clobber expansion invalidates caller.
    for ([_]Case{
        .{ .value = 42, .hits = 0 },
        .{ .value = 42, .hits = 2 },
        .{ .value = 99, .hits = 1 },
        .{ .sum = true, .hits = 0 },
        .{ .sum = true, .hits = 2 },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        var leaf = try ssa.SsaBuilder.init(a, "dep", &.{ .u64, .u64 }, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        const x = try leaf.param(0);
        const y = try leaf.param(1);
        try leaf.ret(if (case.sum)
            try leaf.sub(try leaf.add(x, y), try leaf.mul(x, y))
        else
            try leaf.constU64(case.value));
        const dep = try m.addFunction(a, try leaf.finish());
        var caller = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
        defer caller.deinit();
        caller.switchToBlock(try caller.createBlock());
        const live = try caller.param(0);
        const res = try caller.call(dep, .u64, &.{ live, try caller.constU64(7) });
        try caller.ret(try caller.add(res, live));
        _ = try m.addFunction(a, try caller.finish());

        var cache = try saved.Store.open(a, t.io, root, .{ .name = "x86-ipra-serial" }, .x86_64_linux, .{}, &m);
        const expected = try x86.compileModule(a, &m, .native);
        const actual = try x86.compileStored(a, &m, .native, .{}, &cache);
        try t.expectEqual(case.hits, cache.pack.hits);
        try t.expectEqualSlices(u8, expected.bytes.items, actual.bytes.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
    }
    // Parallel (17 functions >= 16): tracks register clobbers and unwind tables across store reuse.
    for ([_]Case{
        .{ .hits = 0 },
        .{ .hits = 17 },
        .{ .sum = true, .hits = 0 },
        .{ .sum = true, .hits = 17 },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{ .personality = 16 };
        for (0..16) |i| {
            var b = try ssa.SsaBuilder.init(a, "client", &.{.u64}, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const live = try b.param(0);
            const first = try b.call(16, .u64, &.{ live, try b.constU64(i) });
            const second = try b.call(16, .u64, &.{ first, live });
            try b.ret(try b.add(second, live));
            _ = try m.addFunction(a, try b.finish());
        }
        var leaf = try ssa.SsaBuilder.init(a, "dep", &.{ .u64, .u64 }, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        const x = try leaf.param(0);
        const y = try leaf.param(1);
        try leaf.ret(if (case.sum)
            try leaf.sub(try leaf.add(x, y), try leaf.mul(x, y))
        else
            try leaf.constU64(42));
        _ = try m.addFunction(a, try leaf.finish());

        var cache = try saved.Store.open(a, t.io, root, .{ .name = "x86-ipra-parallel" }, .x86_64_linux, .{}, &m);
        const expected = try x86.compileModule(a, &m, .native);
        const actual = try x86.compileStored(a, &m, .native, .{}, &cache);
        try t.expectEqual(case.hits, cache.pack.hits);
        try t.expectEqualSlices(u8, expected.bytes.items, actual.bytes.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
        try t.expectEqualSlices(u32, expected.fn_byte_offsets.items, actual.fn_byte_offsets.items);
        try t.expectEqualDeep(expected.unwind, actual.unwind);
        for (actual.unwind.entries, 0..) |entry, i| try t.expectEqual(i != 16, entry.at != null);
    }
}

test "x86 native store invalidates callers when leaf FP clobbers expand (serial and parallel)" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const root = try dir.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(root);
    const Case = struct { touch_xmm: bool = false, value: u64 = 11, hits: usize };

    // Serial (2 functions): private constant edit reuses FP caller; touching XMM in leaf invalidates caller.
    for ([_]Case{
        .{ .value = 11, .hits = 0 },
        .{ .value = 11, .hits = 2 },
        .{ .value = 29, .hits = 1 },
        .{ .touch_xmm = true, .hits = 0 },
        .{ .touch_xmm = true, .hits = 2 },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        var leaf = try ssa.SsaBuilder.init(a, "dep_fp", &.{ .u64, .u64 }, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        const x = try leaf.param(0);
        const y = try leaf.param(1);
        if (case.touch_xmm) {
            const fx = try leaf.convertFloat(x, .f64, false);
            const fy = try leaf.convertFloat(y, .f64, false);
            const f1 = try leaf.fadd(fx, fy);
            const f2 = try leaf.fmul(fx, f1);
            const f3 = try leaf.fsub(f2, fy);
            try leaf.ret(try leaf.convertFloat(try leaf.fadd(f1, try leaf.fadd(f2, f3)), .u64, false));
        } else {
            try leaf.ret(try leaf.add(x, try leaf.constU64(case.value)));
        }
        const dep = try m.addFunction(a, try leaf.finish());

        var caller = try ssa.SsaBuilder.init(a, "caller_fp", &.{ .f64, .f64, .f64, .u64 }, .f64);
        defer caller.deinit();
        caller.switchToBlock(try caller.createBlock());
        const f0 = try caller.param(0);
        const f1 = try caller.param(1);
        const f2 = try caller.param(2);
        const n = try caller.param(3);
        const k = try caller.call(dep, .u64, &.{ n, try caller.constU64(3) });
        const fk = try caller.convertFloat(k, .f64, false);
        try caller.ret(try caller.fadd(try caller.fadd(f0, f1), try caller.fadd(f2, fk)));
        _ = try m.addFunction(a, try caller.finish());

        var cache = try saved.Store.open(a, t.io, root, .{ .name = "x86-fp-ipra-serial" }, .x86_64_linux, .{}, &m);
        const expected = try x86.compileModule(a, &m, .native);
        const actual = try x86.compileStored(a, &m, .native, .{}, &cache);
        try t.expectEqual(case.hits, cache.pack.hits);
        try t.expectEqualSlices(u8, expected.bytes.items, actual.bytes.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
    }

    // Parallel transitive (18 functions >= 16): `fp_client[0..15] -> mid(16) -> leaf(17)` propagates
    // transitive FP clobber masks across dependency waves and invalidates all 17 callers when leaf touches XMM.
    for ([_]Case{
        .{ .touch_xmm = false, .hits = 0 },
        .{ .touch_xmm = false, .hits = 18 },
        .{ .touch_xmm = true, .hits = 0 },
        .{ .touch_xmm = true, .hits = 18 },
    }) |case| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        for (0..16) |i| {
            var b = try ssa.SsaBuilder.init(a, "fp_client", &.{ .f64, .f64, .f64, .u64 }, .f64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const f0 = try b.param(0);
            const f1 = try b.param(1);
            const f2 = try b.param(2);
            const n = try b.param(3);
            const k = try b.call(16, .u64, &.{ n, try b.constU64(i + 1) });
            const fk = try b.convertFloat(k, .f64, false);
            try b.ret(try b.fadd(try b.fadd(f0, f1), try b.fadd(f2, fk)));
            _ = try m.addFunction(a, try b.finish());
        }
        var mid = try ssa.SsaBuilder.init(a, "mid_int", &.{ .u64, .u64 }, .u64);
        defer mid.deinit();
        mid.switchToBlock(try mid.createBlock());
        const mx = try mid.param(0);
        const my = try mid.param(1);
        const mr = try mid.call(17, .u64, &.{ mx, my });
        try mid.ret(try mid.add(mr, try mid.constU64(1)));
        _ = try m.addFunction(a, try mid.finish());

        var leaf = try ssa.SsaBuilder.init(a, "dep_fp_par", &.{ .u64, .u64 }, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        const x = try leaf.param(0);
        const y = try leaf.param(1);
        if (case.touch_xmm) {
            const fx = try leaf.convertFloat(x, .f64, false);
            const fy = try leaf.convertFloat(y, .f64, false);
            const f1 = try leaf.fadd(fx, fy);
            const f2 = try leaf.fmul(fx, f1);
            const f3 = try leaf.fsub(f2, fy);
            try leaf.ret(try leaf.convertFloat(try leaf.fadd(f1, try leaf.fadd(f2, f3)), .u64, false));
        } else {
            try leaf.ret(try leaf.add(x, y));
        }
        _ = try m.addFunction(a, try leaf.finish());

        var cache = try saved.Store.open(a, t.io, root, .{ .name = "x86-fp-ipra-parallel" }, .x86_64_linux, .{}, &m);
        const expected = try x86.compileModule(a, &m, .native);
        const actual = try x86.compileStored(a, &m, .native, .{}, &cache);
        try t.expectEqual(case.hits, cache.pack.hits);
        try t.expectEqualSlices(u8, expected.bytes.items, actual.bytes.items);
        try t.expectEqualSlices(u32, expected.fn_frame_sizes.items, actual.fn_frame_sizes.items);
        try t.expectEqualSlices(u32, expected.fn_byte_offsets.items, actual.fn_byte_offsets.items);
        // When leaf is pure integer, parallel transitive IPRA gives client 0 zero XMM stack frame!
        if (!case.touch_xmm) try t.expectEqual(@as(u32, 0), actual.fn_frame_sizes.items[0]);
    }
}

test "x86 cold-tail splitting executes hot/cold paths, caches deterministically, and preserves sorted FDEs" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const root = try dir.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(root);

    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var m: ssa.Module = .{};
    // 0: personality / cold helper
    var p_b = try ssa.SsaBuilder.init(a, "cold_helper", &.{.u64}, .u64);
    defer p_b.deinit();
    p_b.switchToBlock(try p_b.createBlock());
    try p_b.ret(try p_b.add(try p_b.param(0), try p_b.constU64(100)));
    var cold_fn = try p_b.finish();
    cold_fn.attrs.cold = true;
    const cold_id = try m.addFunction(a, cold_fn);
    m.personality = cold_id;

    // 1..16: 16 hot callers (>= 16 exercises parallel batch + store!) each with a cold slow/rejoin path
    //        that calls `cold_helper`, reads rodata, and rejoins the hot return block.
    const msg_off = try m.addRodata(a, "cold-tail-msg\x00");
    for (0..16) |k| {
        var b = try ssa.SsaBuilder.init(a, "hot_with_cold_tail", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        const hot_ret = try b.createBlock();
        const cold_err = try b.createBlock();
        b.switchToBlock(entry);
        const x = try b.param(0);
        try b.writeVar(0, entry, try b.add(x, try b.constU64(k + 1)));
        try b.branch(try b.cmp(.cmp_ult, x, try b.constU64(10)), hot_ret, cold_err);
        b.switchToBlock(hot_ret);
        try b.ret(try b.readVar(0, hot_ret));
        b.switchToBlock(cold_err);
        const ptr = try b.strPtr(msg_off, 14);
        const ch = try b.load8(ptr, 0);
        const res = try b.call(cold_id, .u64, &.{try b.add(x, ch)});
        try b.writeVar(0, cold_err, res);
        try b.jump(hot_ret);
        _ = try m.addFunction(a, try b.finish());
    }
    try ssa.validateModule(a, &m);

    // Compare unsplit (`order_functions = false`) vs split (`order_functions = true`) + warm store reuse.
    const unsplit = try x86.compileStoredWithLayout(a, &m, .native, .{}, null, false);
    const split_fresh = try x86.compileStoredWithLayout(a, &m, .native, .{}, null, true);
    try t.expectEqual(@as(u32, 0), unsplit.cold_code_offset);
    try t.expect(split_fresh.cold_code_offset > 0);
    try t.expect(split_fresh.cold_code_offset < split_fresh.code_len);
    // Every hot function's hot prefix shrunk below its unsplit size!
    for (1..17) |id| {
        try t.expect(split_fresh.fn_byte_lens.items[id] < unsplit.fn_byte_lens.items[id]);
    }
    // `.eh_frame` entries stay strictly sorted by PC and include cold-tail FDEs past `cold_code_offset`.
    var cold_fdes: usize = 0;
    for (split_fresh.unwind.entries, 0..) |entry, idx| {
        if (idx > 0) try t.expect(entry.function >= split_fresh.unwind.entries[idx - 1].function);
        if (entry.at != null and entry.function >= split_fresh.cold_code_offset) cold_fdes += 1;
    }
    try t.expectEqual(@as(usize, 16), cold_fdes);

    // Same `Store` reused across unsplit and split builds must stay isolated and hit on repeat.
    for ([_]struct { order: bool, hits: usize }{
        .{ .order = false, .hits = 0 },
        .{ .order = false, .hits = 17 },
        .{ .order = true, .hits = 0 },
        .{ .order = true, .hits = 17 },
    }) |tc| {
        var cache = try saved.Store.open(a, t.io, root, .{ .name = "x86-cold-split-store" }, .x86_64_linux, .{}, &m);
        const got = try x86.compileStoredWithLayout(a, &m, .native, .{}, &cache, tc.order);
        try t.expectEqual(tc.hits, cache.pack.hits);
        const want = if (tc.order) split_fresh else unsplit;
        try t.expectEqualSlices(u8, want.bytes.items, got.bytes.items);
        try t.expectEqualSlices(u32, want.fn_byte_offsets.items, got.fn_byte_offsets.items);
        try t.expectEqualSlices(u32, want.fn_byte_lens.items, got.fn_byte_lens.items);
        try t.expectEqual(want.cold_code_offset, got.cold_code_offset);
        try t.expectEqualDeep(want.unwind, got.unwind);
    }

    // Execute both hot fast path and split cold->hot rejoin path via JIT on x86-64 hosts.
    if (comptime builtin.cpu.arch == .x86_64) {
        const jit = @import("../jit.zig");
        var loaded = try jit.JitArena.load(a, &split_fresh);
        defer loaded.deinit();
        const run_f1 = try loaded.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, 1);
        const run_f16 = try loaded.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, 16);
        // Hot path (x < 10): returns x + (k + 1)
        try t.expectEqual(@as(u64, 6), run_f1(5));
        try t.expectEqual(@as(u64, 21), run_f16(5));
        // Split cold path (x >= 10): loads 'c' (99) from rodata, calls cold_helper(x + 99) -> x + 199, rejoins hot_ret!
        try t.expectEqual(@as(u64, 211), run_f1(12));
        try t.expectEqual(@as(u64, 214), run_f16(15));
    }
}

test "x86 native store isolates non-leaf r15 codegen between SFI-free and SFI-bearing modules" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const root = try dir.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(root);

    const build = struct {
        fn make(a: Allocator, with_sfi: bool) !struct { m: ssa.Module, caller_id: ssa.FnId } {
            var m: ssa.Module = .{};
            var helper = try ssa.SsaBuilder.init(a, "helper", &.{.u64}, .u64);
            defer helper.deinit();
            helper.switchToBlock(try helper.createBlock());
            try helper.ret(try helper.add(try helper.param(0), try helper.constU64(1)));
            const helper_id = try m.addFunction(a, try helper.finish());

            const pts = [6]ssa.IrType{ .u64, .u64, .u64, .u64, .u64, .u64 };
            var b = try ssa.SsaBuilder.init(a, "caller", &pts, .u64);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            var ps: [6]ssa.ValueId = undefined;
            for (&ps, 0..) |*p, k| p.* = try b.param(@intCast(k));
            const fp = try b.fnPtr(helper_id);
            var live: [10]ssa.ValueId = undefined;
            for (0..5) |k| {
                live[k] = try b.add(ps[k], try b.constU64(k + 5));
                live[k + 5] = try b.bitXor(ps[k + 1], try b.constU64((k + 1) * 17));
            }
            var acc = try b.callIndirect(fp, .u64, &.{live[0]});
            for (live) |v| acc = try b.add(acc, v);
            for (live) |v| acc = try b.bitXor(acc, v);
            try b.ret(acc);
            const caller_id = try m.addFunction(a, try b.finish());

            if (with_sfi) {
                var sib = try ssa.SsaBuilder.init(a, "sfi_sib", &.{.u64}, .u64);
                defer sib.deinit();
                sib.switchToBlock(try sib.createBlock());
                try sib.ret(try sib.sfiLoad64(try sib.param(0)));
                _ = try m.addFunction(a, try sib.finish());
            }
            return .{ .m = m, .caller_id = caller_id };
        }

        fn writesR15(bytes: []const u8) bool {
            const dec = decode.Decoder{ .code = bytes };
            var pos: u32 = 0;
            while (pos < bytes.len) {
                const s = dec.decode(pos).?;
                if (s.rd == 15 or s.rd2 == 15) return true;
                pos = s.next;
            }
            return false;
        }
    };

    for ([_]struct { with_sfi: bool, hits: usize, want_r15: bool }{
        .{ .with_sfi = false, .hits = 0, .want_r15 = true },
        .{ .with_sfi = false, .hits = 2, .want_r15 = true },
        .{ .with_sfi = true, .hits = 0, .want_r15 = false },
        .{ .with_sfi = true, .hits = 3, .want_r15 = false },
    }) |tc| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const built = try build.make(a, tc.with_sfi);
        var cache = try saved.Store.open(
            a,
            t.io,
            root,
            .{ .name = "x86-r15-sfi-isolation" },
            .x86_64_linux,
            .{},
            &built.m,
        );
        const got = try x86.compileStored(a, &built.m, .native, .{}, &cache);
        try t.expectEqual(tc.hits, cache.pack.hits);
        try t.expectEqual(tc.want_r15, build.writesR15(got.functionBytes(built.caller_id)));
    }
}

test "x86 PGO outlines and splits 0-sample callee arms, packs cold loops, and rekeys native-1 cleanly" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const root = try dir.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(root);

    const build = struct {
        fn make(a: Allocator, caller_cnt: u64, hot_cnt: u64, zero_cnt: u64, cold_loop_attr: bool) !ssa.Module {
            var m: ssa.Module = .{};
            // 0: hot_callee (non-cold)
            {
                var b = try ssa.SsaBuilder.init(a, "hot_callee", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                try b.ret(try b.add(try b.param(0), try b.constU64(11)));
                var f = try b.finish();
                f.profile_count = hot_cnt;
                _ = try m.addFunction(a, f);
            }
            // 1: zero_callee (never marked attrs.cold — coldness comes purely from 0 profile samples!)
            {
                var b = try ssa.SsaBuilder.init(a, "zero_callee", &.{.u64}, .u64);
                defer b.deinit();
                b.switchToBlock(try b.createBlock());
                try b.ret(try b.add(try b.param(0), try b.constU64(97)));
                var f = try b.finish();
                f.profile_count = zero_cnt;
                _ = try m.addFunction(a, f);
            }
            // 2: caller with an inline 0-sample slow arm between entry and hot continuation
            {
                var b = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
                defer b.deinit();
                const entry = try b.createBlock();
                const zero_arm = try b.createBlock();
                const hot_arm = try b.createBlock();
                const join = try b.createBlock();

                b.switchToBlock(entry);
                const x = try b.param(0);
                try b.branch(try b.cmp(.cmp_ult, x, try b.constU64(10)), hot_arm, zero_arm);

                b.switchToBlock(zero_arm);
                const s0 = try b.mul(x, try b.constU64(3));
                const s1 = try b.add(s0, try b.constU64(19));
                const s2 = try b.call(1, .u64, &.{s1});
                const s3 = try b.bitXor(s2, try b.constU64(0x55));
                try b.writeVar(0, zero_arm, s3);
                try b.jump(join);

                b.switchToBlock(hot_arm);
                const h0 = try b.call(0, .u64, &.{x});
                try b.writeVar(0, hot_arm, h0);
                try b.jump(join);

                b.switchToBlock(join);
                try b.ret(try b.readVar(0, join));

                var f = try b.finish();
                f.profile_count = caller_cnt;
                _ = try m.addFunction(a, f);
            }
            // 3: cold loop function to verify cold functions skip 16-byte loop alignment NOP padding
            {
                var b = try ssa.SsaBuilder.init(a, "cold_loop", &.{.u64}, .u64);
                defer b.deinit();
                const entry = try b.createBlock();
                const loop = try b.createBlock();
                const exit = try b.createBlock();
                b.switchToBlock(entry);
                const n = try b.param(0);
                try b.writeVar(0, entry, n);
                try b.writeVar(1, entry, try b.constU64(0));
                try b.jump(loop);
                b.switchToBlock(loop);
                const i = try b.readVar(0, loop);
                const acc = try b.readVar(1, loop);
                const next_acc = try b.add(acc, i);
                const next_i = try b.sub(i, try b.constU64(1));
                try b.writeVar(0, loop, next_i);
                try b.writeVar(1, loop, next_acc);
                try b.branch(next_i, loop, exit);
                try b.sealBlock(loop);
                b.switchToBlock(exit);
                try b.sealBlock(exit);
                try b.ret(next_acc);
                var f = try b.finish();
                f.attrs.cold = cold_loop_attr;
                _ = try m.addFunction(a, f);
            }
            return m;
        }
    };

    // 1. Compare unprofiled vs profiled hot/cold split & cold-function loop density.
    {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const unprof_m = try build.make(a, 0, 0, 0, false);
        const prof_m = try build.make(a, 5000, 4000, 0, true);
        var unprof = try x86.compileStoredWithLayout(a, &unprof_m, .native, .{}, null, true);
        defer unprof.deinit(a);
        var prof = try x86.compileStoredWithLayout(a, &prof_m, .native, .{}, null, true);
        defer prof.deinit(a);

        // Without profile, zero_arm is not cold -> no cold split section.
        try t.expectEqual(@as(u32, 0), unprof.cold_code_offset);
        // With profile, caller's 0-sample callee arm splits cleanly into the cold section, shrinking hot caller bytes!
        try t.expect(prof.cold_code_offset != 0);
        try t.expect(prof.fn_byte_lens.items[2] < unprof.fn_byte_lens.items[2]);
        // Cold loop function omits 16-byte loop alignment padding so it is strictly <= hot version.
        try t.expect(prof.fn_byte_lens.items[3] <= unprof.fn_byte_lens.items[3]);

        if (comptime builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux) {
            const jit = @import("../jit.zig");
            var loaded = try jit.JitArena.load(a, &prof);
            defer loaded.deinit();
            const run_caller = try loaded.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, 2);
            const run_loop = try loaded.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, 3);
            try t.expectEqual(@as(u64, 16), run_caller(5));
            try t.expectEqual(@as(u64, ((12 * 3 + 19) + 97) ^ 0x55), run_caller(12));
            try t.expectEqual(@as(u64, 15), run_loop(5));
        }
    }

    // 2. Verify native-1 cache keys rekey cleanly when callee profile counts or cold loop attrs change,
    //    hit on repeat, and reuse caller on minor within-bucket callee jitter.
    const Step = struct { caller: u64, hot: u64, zero: u64, cold_loop: bool = false, want_hits: usize };
    for ([_]Step{
        .{ .caller = 5000, .hot = 4096, .zero = 0, .want_hits = 0 },
        .{ .caller = 5000, .hot = 4096, .zero = 0, .want_hits = 4 },
        // Flipping callee heat buckets (4096 vs 0 -> 0 vs 4096) must invalidate caller + both callees;
        // unrelated function 3 still hits.
        .{ .caller = 5000, .hot = 0, .zero = 4096, .want_hits = 1 },
        .{ .caller = 5000, .hot = 0, .zero = 4096, .want_hits = 4 },
        // Minor within-bucket jitter on callee 1 (4096 -> 4200, same log2 bucket 13) keeps caller cached (3 hits)!
        .{ .caller = 5000, .hot = 0, .zero = 4200, .want_hits = 3 },
        // Toggling `attrs.cold` on cold_loop (affects loop alignment) rekeys only function 3 (3 hits).
        .{ .caller = 5000, .hot = 0, .zero = 4200, .cold_loop = true, .want_hits = 3 },
        .{ .caller = 5000, .hot = 0, .zero = 4200, .cold_loop = true, .want_hits = 4 },
    }) |step| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const m = try build.make(a, step.caller, step.hot, step.zero, step.cold_loop);
        var cache = try saved.Store.open(
            a,
            t.io,
            root,
            .{ .name = "x86-pgo-rekey" },
            .x86_64_linux,
            .{},
            &m,
        );
        var cached = try x86.compileStoredWithLayout(a, &m, .native, .{}, &cache, true);
        defer cached.deinit(a);
        var fresh = try x86.compileStoredWithLayout(a, &m, .native, .{}, null, true);
        defer fresh.deinit(a);
        try t.expectEqual(step.want_hits, cache.pack.hits);
        try t.expectEqualSlices(u8, fresh.bytes.items, cached.bytes.items);
        try t.expectEqual(fresh.cold_code_offset, cached.cold_code_offset);
    }
}

test "x86 parallel CSR callers, merge, and warm 0-miss store match fresh compilation with relocations" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const root = try dir.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(root);

    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var m: ssa.Module = .{ .personality = 0 };
    const ro_off = try m.addAlignedRodata(a, "hello-reloc-world", 1);
    const gl_off = try m.addGlobal(a, &@as([16]u8, @splat(0x5a)), 8);
    const ext_sym = try m.internExternSym(a, "memcpy");

    // 0..7: leaf functions with varied register clobbers
    for (0..8) |i| {
        var b = try ssa.SsaBuilder.init(a, "leaf", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        try b.ret(try b.add(p, try b.constU64(i * 3 + 1)));
        _ = try m.addFunction(a, try b.finish());
    }
    // 8..23: mid-tier callers (call leaves + touch rodata, globals, externs, fn_ptr)
    for (0..16) |i| {
        var b = try ssa.SsaBuilder.init(a, "mid", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const r = try b.call(@intCast(i % 8), .u64, &.{p});
        const s = try b.strPtr(ro_off, 1);
        const g = try b.globalAddr(gl_off);
        const e = try b.externAddr(ext_sym);
        const fp = try b.fnPtr(@intCast((i + 1) % 8));
        try b.ret(try b.add(try b.add(r, s), try b.add(g, try b.add(e, fp))));
        _ = try m.addFunction(a, try b.finish());
    }
    // 24..39: top-tier callers (multi-wave transitive calls + a 2-node cycle on 38<->39)
    for (0..16) |i| {
        var b = try ssa.SsaBuilder.init(a, "top", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        const target: ssa.FnId = if (i == 14) 39 else if (i == 15) 38 else @intCast(8 + i);
        const r = try b.call(target, .u64, &.{p});
        try b.ret(try b.add(r, try b.constU64(i)));
        _ = try m.addFunction(a, try b.finish());
    }

    var serial = try x86.compileStoredWithOptions(
        a,
        &m,
        .native,
        .{},
        null,
        .{ .order_functions = true, .build_local_opt = true, .test_force_serial = true },
    );
    defer serial.deinit(a);

    var fresh = try x86.compileStoredWithOptions(
        a,
        &m,
        .native,
        .{},
        null,
        .{ .order_functions = true, .build_local_opt = true },
    );
    defer fresh.deinit(a);
    try t.expectEqualSlices(u8, serial.bytes.items, fresh.bytes.items);
    try t.expectEqualSlices(u32, serial.fn_byte_offsets.items, fresh.fn_byte_offsets.items);
    try t.expectEqualSlices(u32, serial.fn_byte_lens.items, fresh.fn_byte_lens.items);
    try t.expectEqualSlices(u32, serial.fn_frame_sizes.items, fresh.fn_frame_sizes.items);
    try t.expectEqualSlices(common.GlobalPatch, serial.global_patches.items, fresh.global_patches.items);
    try t.expectEqualSlices(common.ExternPatch, serial.extern_patches.items, fresh.extern_patches.items);
    try t.expectEqualDeep(serial.unwind, fresh.unwind);

    // Cold populate then warm 100%-hit reuse (exercises 0-miss `Store.capture` fast path).
    for ([_]usize{ 0, 40 }) |want_hits| {
        var cache = try saved.Store.open(
            a,
            t.io,
            root,
            .{ .name = "x86-parallel-merge-warm" },
            .x86_64_linux,
            .{},
            &m,
        );
        var cached = try x86.compileStoredWithOptions(
            a,
            &m,
            .native,
            .{},
            &cache,
            .{ .order_functions = true, .build_local_opt = true },
        );
        defer cached.deinit(a);
        try t.expectEqual(want_hits, cache.pack.hits);
        try t.expectEqualSlices(u8, fresh.bytes.items, cached.bytes.items);
        try t.expectEqualSlices(u32, fresh.fn_byte_offsets.items, cached.fn_byte_offsets.items);
        try t.expectEqualSlices(u32, fresh.fn_byte_lens.items, cached.fn_byte_lens.items);
        try t.expectEqualSlices(u32, fresh.fn_frame_sizes.items, cached.fn_frame_sizes.items);
        try t.expectEqualSlices(common.GlobalPatch, fresh.global_patches.items, cached.global_patches.items);
        try t.expectEqualSlices(common.ExternPatch, fresh.extern_patches.items, cached.extern_patches.items);
        try t.expectEqualDeep(fresh.unwind, cached.unwind);
    }
}

test "x86 cold miss lowering resets per-worker scratch instead of retaining it in output arenas" {
    const t = std.testing;
    const PeakAllocator = struct {
        child: Allocator,
        live: usize = 0,
        peak: usize = 0,

        fn allocator(self: *@This()) Allocator {
            return .{
                .ptr = self,
                .vtable = &.{
                    .alloc = alloc,
                    .resize = resize,
                    .remap = remap,
                    .free = free,
                },
            };
        }

        fn alloc(ctx: *anyopaque, len: usize, alignment: mem.Alignment, ra: usize) ?[*]u8 {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            const ptr = self.child.rawAlloc(len, alignment, ra) orelse return null;
            self.live += len;
            if (self.live > self.peak) self.peak = self.live;
            return ptr;
        }

        fn resize(ctx: *anyopaque, buf: []u8, alignment: mem.Alignment, new_len: usize, ra: usize) bool {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            if (!self.child.rawResize(buf, alignment, new_len, ra)) return false;
            self.live = self.live - buf.len + new_len;
            if (self.live > self.peak) self.peak = self.live;
            return true;
        }

        fn remap(ctx: *anyopaque, buf: []u8, alignment: mem.Alignment, new_len: usize, ra: usize) ?[*]u8 {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            const ptr = self.child.rawRemap(buf, alignment, new_len, ra) orelse return null;
            self.live = self.live - buf.len + new_len;
            if (self.live > self.peak) self.peak = self.live;
            return ptr;
        }

        fn free(ctx: *anyopaque, buf: []u8, alignment: mem.Alignment, ra: usize) void {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            self.child.rawFree(buf, alignment, ra);
            self.live -= buf.len;
        }
    };

    const Stub = struct {
        fn lower(
            a: Allocator,
            _: *const ssa.Function,
            _: CodegenMode,
            _: CpuFeatures,
            _: ?[]const u32,
            _: ?[]const u16,
            _: CompileOpts,
            result: *FunctionCode,
            _: ?*@import("../../ir/explain.zig").Trace,
        ) CodegenError!u32 {
            // Mirrors `compileFunction`: creates an inner ArenaAllocator backed by `a` that allocates
            // substantial per-function scratch (both small and large blocks) and drops it on return.
            var inner = heap.ArenaAllocator.init(a);
            defer inner.deinit();
            const tmp = inner.allocator();
            const small_scratch = try tmp.alloc(u8, 64 << 10);
            @memset(small_scratch, 0xaa);
            const large_scratch = try tmp.alloc(u8, 512 << 10);
            @memset(large_scratch, 0xbb);
            try result.bytes.append(a, 0xc3);
            return 0;
        }
    };

    var build_arena = heap.ArenaAllocator.init(t.allocator);
    defer build_arena.deinit();
    const ba = build_arena.allocator();

    var m: ssa.Module = .{};
    for (0..64) |i| {
        var b = try ssa.SsaBuilder.init(ba, "f", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        try b.ret(try b.add(p, try b.constU64(i)));
        _ = try m.addFunction(ba, try b.finish());
    }

    // 1. Direct `Batch.emit` peak check: 64 cold misses * 576 KiB scratch = ~36 MiB if leaked;
    //    with per-miss scratch reset, peak stays under 4 MiB and retained scratch <= worker_scratch_kept.
    {
        var peak: PeakAllocator = .{ .child = t.allocator };
        const results = try t.allocator.alloc(FunctionCode, 64);
        defer t.allocator.free(results);
        @memset(results, .{});
        var workers = [_]FastArena{FastArena.init(peak.allocator())};
        defer workers[0].deinit();
        var scratches = [_]FastArena{FastArena.init(peak.allocator())};
        defer scratches[0].deinit();
        const batch: Batch = .{
            .module = &m,
            .mode = .native,
            .cpu = .{},
            .split_cold = false,
            .allow_nonleaf_r15 = true,
            .build_local_opt = false,
            .full_abi = fullCallerSaved(.native),
            .full_fp_abi = fullFpCallerSaved(.native),
            .masks = null,
            .fp_masks = null,
            .results = results,
            .arenas = &workers,
            .scratches = &scratches,
            .sorted = &.{},
            .lower = Stub.lower,
            .store = null,
        };
        for (0..64) |i| batch.emit(0, i);
        for (results) |*r| {
            try t.expectEqual(@as(u32, 0), try r.frame);
            try t.expectEqualSlices(u8, &.{0xc3}, r.bytes.items);
        }
        try t.expect(peak.peak < 4 << 20);
        try t.expect(workers[0].capacity() < 256 << 10);
        try t.expect(scratches[0].capacity() <= Batch.worker_scratch_kept);
    }

    // 2. End-to-end `compileWithOptions` with an arena-backed caller allocator across both
    //    serial (< 16 functions) and parallel (>= 16 functions) paths must not retain scratch.
    for ([_]usize{ 15, 64 }) |fn_count| {
        var sub: ssa.Module = .{};
        for (0..fn_count) |i| _ = try sub.addFunction(ba, m.functions.items[i]);
        var peak: PeakAllocator = .{ .child = t.allocator };
        var caller_arena = heap.ArenaAllocator.init(peak.allocator());
        defer caller_arena.deinit();
        var compiled = try compileWithOptions(
            caller_arena.allocator(),
            &sub,
            .native,
            .{},
            Stub.lower,
            null,
            .{},
        );
        defer compiled.deinit(caller_arena.allocator());
        try t.expectEqual(fn_count, compiled.fn_byte_lens.items.len);
        try t.expect(peak.peak < 2 << 20);
    }
}

test "x86 FunctionCode.Saved zero-copy decodeRow borrows code bytes and rejects truncated input" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const raw_code = [_]u8{ 0x55, 0x48, 0x89, 0xe5, 0xb8, 0x2a, 0x00, 0x00, 0x00, 0x5d, 0xc3 };
    const refs = [_]Relocation{.{ .data = .{ .word_idx = 2, .rodata_offset = 16, .rd = 0 } }};
    const orig: FunctionCode.Saved = .{
        .bytes = &raw_code,
        .refs = @constCast(&refs),
        .landings = &.{},
        .split_branches = &.{},
        .cold_split_offset = 0,
        .frame = 16,
        .unwinding = null,
        .mask = 0x5,
        .fp_mask = 0x3,
    };

    var w: squeeze.Writer = .{ .by = {}, .a = a };
    try FunctionCode.Saved.encodeRow(&w, &orig);

    var r: squeeze.Reader = .{ .by = {}, .bytes = w.bytes.items };
    const decoded = try FunctionCode.Saved.decodeRow(&r, a);
    try t.expectEqualSlices(u8, &raw_code, decoded.bytes);
    // Zero-copy guarantee: decoded code bytes slice directly into the pack row buffer.
    try t.expectEqual(@intFromPtr(w.bytes.items.ptr) + 4, @intFromPtr(decoded.bytes.ptr));
    try t.expectEqual(orig.frame, decoded.frame);
    try t.expectEqual(orig.mask, decoded.mask);
    try t.expectEqual(orig.fp_mask, decoded.fp_mask);

    var restored: FunctionCode = .{};
    restored.restore(decoded);
    try t.expectEqual(@as(usize, 0), restored.bytes.items.len);
    try t.expectEqualSlices(u8, &raw_code, restored.codeBytes());

    // Truncated length header or code body must fail with OutOfStep.
    var bad_hdr: squeeze.Reader = .{ .by = {}, .bytes = w.bytes.items[0..2] };
    try t.expectError(error.OutOfStep, FunctionCode.Saved.decodeRow(&bad_hdr, a));
    var bad_body: squeeze.Reader = .{ .by = {}, .bytes = w.bytes.items[0..8] };
    try t.expectError(error.OutOfStep, FunctionCode.Saved.decodeRow(&bad_body, a));
}

test "x86 build_local_opt promotes stack loop slots and rebinds shifted module refs across native-1 cache hits" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);

    const Build = struct {
        fn makeModule(alloc: Allocator, shift: bool) !ssa.Module {
            var m: ssa.Module = .{};
            try m.rodata.appendSlice(alloc, if (shift) "PADDING_OFFSET__hello" else "hello");
            const str_off: u32 = if (shift) 16 else 0;
            const glob_off: u32 = if (shift) 32 else 8;
            if (shift) {
                var dummy = try ssa.SsaBuilder.init(alloc, "dummy", &.{}, .u64);
                defer dummy.deinit();
                dummy.switchToBlock(try dummy.createBlock());
                try dummy.ret(try dummy.constU64(99));
                _ = try m.addFunction(alloc, try dummy.finish());
            }
            var callee = try ssa.SsaBuilder.init(alloc, "callee", &.{ .ptr, .ptr, .u64 }, .u64);
            defer callee.deinit();
            callee.switchToBlock(try callee.createBlock());
            try callee.ret(try callee.param(2));
            const callee_id = try m.addFunction(alloc, try callee.finish());

            var b = try ssa.SsaBuilder.init(alloc, "caller", &.{.u64}, .u64);
            defer b.deinit();
            const entry = try b.createBlock();
            const head = try b.createBlock();
            const body = try b.createBlock();
            const exit = try b.createBlock();

            b.switchToBlock(entry);
            const n = try b.param(0);
            const i_slot = try b.stackAlloc(8, 8);
            const acc_slot = try b.stackAlloc(8, 8);
            try b.store64(i_slot, try b.constU64(0), 0);
            try b.store64(acc_slot, try b.constU64(0), 0);
            try b.jump(head);

            b.switchToBlock(head);
            const cur_i = try b.load64(i_slot, 0);
            try b.branch(try b.cmp(.cmp_ult, cur_i, n), body, exit);

            b.switchToBlock(body);
            const s_ptr = try b.strPtr(str_off, 5);
            const g_ptr = try b.globalAddr(glob_off);
            const cur_acc = try b.load64(acc_slot, 0);
            const v = try b.call(callee_id, .u64, &.{ s_ptr, g_ptr, cur_acc });
            try b.store64(acc_slot, try b.add(v, cur_i), 0);
            try b.store64(i_slot, try b.add(cur_i, try b.constU64(1)), 0);
            try b.jump(head);

            b.switchToBlock(exit);
            try b.ret(try b.load64(acc_slot, 0));
            _ = try m.addFunction(alloc, try b.finish());
            return m;
        }
    };

    var m0 = try Build.makeModule(a, false);
    var unopt = try x86.compileStoredWithOptions(a, &m0, .native, .{}, null, .{ .build_local_opt = false });
    defer unopt.deinit(a);
    var cache0 = try saved.Store.open(a, t.io, root, .{ .name = "build-local-opt" }, .x86_64_linux, .{}, &m0);
    var opt0 = try x86.compileStoredWithOptions(a, &m0, .native, .{}, &cache0, .{ .build_local_opt = true });
    defer opt0.deinit(a);
    // Promoting both stack_alloc loop variables shrinks the emitted caller code vs unoptimized lowering.
    try t.expect(opt0.fn_byte_lens.items[1] < unopt.fn_byte_lens.items[1]);
    try t.expectEqual(@as(usize, 0), cache0.pack.hits);

    // Shift function IDs, rodata offset, and global offset: warm native-1 hit must rebind identically to a fresh build.
    var m1 = try Build.makeModule(a, true);
    var fresh1 = try x86.compileStoredWithOptions(a, &m1, .native, .{}, null, .{ .build_local_opt = true });
    defer fresh1.deinit(a);
    var cache1 = try saved.Store.open(a, t.io, root, .{ .name = "build-local-opt" }, .x86_64_linux, .{}, &m1);
    var cached1 = try x86.compileStoredWithOptions(a, &m1, .native, .{}, &cache1, .{ .build_local_opt = true });
    defer cached1.deinit(a);
    // Both `callee` and `caller` hit native-1 despite shifted IDs/offsets (only `dummy` misses).
    try t.expectEqual(@as(usize, 2), cache1.pack.hits);
    try t.expectEqualSlices(u8, fresh1.bytes.items, cached1.bytes.items);
    try t.expectEqualSlices(common.GlobalPatch, fresh1.global_patches.items, cached1.global_patches.items);
}
