const std = @import("std");
const general = @import("../../fast/general.zig").general;
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const frequency = ssa.frequency;
const common = @import("../common.zig");
const saved = @import("../native_store.zig");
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
    if (end < 4 or end > b.items.len) return error.BranchOutOfRange;
    const delta = @as(i128, target) - @as(i128, end);
    const rel = math.cast(i32, delta) orelse return error.BranchOutOfRange;
    mem.writeInt(i32, b.items[end - 4 ..][0..4], rel, .little);
}

/// Cross-split intra-function `rel32` branch crossing `cold_split_offset` in an unsplit
/// `FunctionCode.bytes` stream. Patched during module layout once hot and cold regions are placed.
pub const SplitBranch = struct {
    disp_off: u32,
    target_off: u32,
};

pub const FunctionCode = struct {
    bytes: Bytes = .empty,
    refs: ArrayListUnmanaged(Relocation) = .empty,
    landings: ArrayListUnmanaged(common.Landing) = .empty,
    split_branches: ArrayListUnmanaged(SplitBranch) = .empty,
    cold_split_offset: u32 = 0,
    frame: CodegenError!u32 = undefined,
    unwinding: ?tables.Frame = null,
    is_leaf: bool = true,
    clobber_mask: u32 = 0,
    fp_clobber_mask: u16 = 0,

    pub const Saved = struct {
        bytes: []u8,
        refs: []Relocation,
        landings: []common.Landing,
        split_branches: []SplitBranch,
        cold_split_offset: u32,
        frame: u32,
        unwinding: ?saved.Frame,
        mask: u32,
        fp_mask: u16,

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
        if (r.cold_split_offset != 0) {
            assert(r.cold_split_offset < r.bytes.items.len);
        } else {
            assert(r.split_branches.items.len == 0);
        }
        return .{
            .bytes = r.bytes.items,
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
            .bytes = .fromOwnedSlice(x.bytes),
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

    fn summarize(
        r: *const FunctionCode,
        masks: []const u32,
        fp_masks: []const u16,
        full_mask: u32,
        full_fp_mask: u16,
    ) decode.ClobberMasks {
        assert(masks.len == fp_masks.len);
        const full: decode.ClobberMasks = .{ .gp = full_mask, .fp = full_fp_mask };
        // A return through a landing pad passed the unwinder, which keeps no volatile registers.
        if (r.bytes.items.len == 0 or r.landings.items.len != 0) return full;
        for (r.refs.items) |ref| {
            if (ref == .external) return full;
        }
        var out = decode.clobberMasks(r.bytes.items, r.refs.items, full_mask, full_fp_mask);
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
    order: []usize,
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

    fn run(self: *const Batch, job: usize, _: *work_pool.WorkerCtx) void {
        self.emit(general, self.order[job]);
    }

    fn emit(self: *const Batch, a: Allocator, i: usize) void {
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
            const found = store.takeWithFlags(a, i, f, self.masks, self.fp_masks, flags, result) catch |err| {
                result.frame = err;
                return;
            };
            if (found) return;
        }
        result.frame = self.lower(
            a,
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
            result,
            @import("../../ir/explain.zig").Trace.get(self.module, i),
        );
        // Windows raises structured exceptions, for which nothing writes tables yet.
        if (result.landings.items.len != 0 and (self.module.personality == null or self.mode != .native)) {
            result.frame = if (result.frame) |_| error.NoUnwindTables else |err| err;
        }
        if (result.frame) |_| {
            if (f.machine == null and f.convention == .system) {
                if (self.masks) |masks| {
                    const learned = result.summarize(masks, self.fp_masks.?, self.full_abi, self.full_fp_abi);
                    result.clobber_mask = learned.gp;
                    result.fp_clobber_mask = learned.fp;
                }
            }
        } else |_| {}
    }

    fn dispatch(self: *Batch, a: Allocator, team: ?*work_pool.WorkPool, jobs: []usize) void {
        if (jobs.len == 0) return;
        if (team) |pool| {
            if (jobs.len == 1) {
                self.emit(general, jobs[0]);
                return;
            }
            mem.sortUnstable(usize, jobs, self.module, heavier);
            self.order = jobs;
            pool.parallelForLpt(jobs.len, self, run);
        } else {
            for (jobs) |i| self.emit(a, i);
        }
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
        const Node = struct {
            remaining: usize = 0,
            callers: ArrayListUnmanaged(ssa.FnId) = .empty,
        };
        const nodes = try scratch.alloc(Node, order.len);
        @memset(nodes, .{});
        var non_leaves: usize = 0;
        var end: usize = 0;
        for (self.results, 0..) |*result, i| {
            if (result.is_leaf) {
                learn(&masks[i], &fp_masks[i], result);
                continue;
            }
            non_leaves += 1;
            const f = &self.module.functions.items[i];
            for (f.insts.items(.op), f.insts.items(.aux)) |op, target| {
                if (op != .call or target >= nodes.len) continue;
                if (self.results[target].is_leaf) continue;
                try nodes[target].callers.append(scratch, @intCast(i));
                nodes[i].remaining += 1;
            }
            if (nodes[i].remaining == 0) {
                assert(end < order.len);
                order[end] = i;
                end += 1;
            }
        }
        var start: usize = 0;
        while (start < end) {
            const jobs = order[start..end];
            self.dispatch(a, team, jobs);
            start = end;
            for (jobs) |i| {
                learn(&masks[i], &fp_masks[i], &self.results[i]);
                for (nodes[i].callers.items) |caller| {
                    assert(nodes[caller].remaining > 0);
                    nodes[caller].remaining -= 1;
                    if (nodes[caller].remaining == 0) {
                        assert(end < order.len);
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
            assert(end < order.len);
            order[end] = i;
            end += 1;
        }
        assert(end == non_leaves);
        self.dispatch(a, team, order[start..end]);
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
    const parallel = count >= 16;
    const backing = if (parallel) general else a;
    const results = try a.alloc(FunctionCode, count);
    defer a.free(results);
    @memset(results, .{});
    defer for (results) |*result| {
        result.bytes.deinit(backing);
        result.refs.deinit(backing);
        result.landings.deinit(backing);
        result.split_branches.deinit(backing);
    };
    const split_cold = order_functions and !mode.isSfi();
    const allow_nonleaf_r15 = !mode.isSfi() and !decode.moduleHasSfi(m);
    const full_abi = fullCallerSaved(mode);
    const full_fp_abi = fullFpCallerSaved(mode);
    const masks = if (ipra and !mode.isSfi() and count != 0) try a.alloc(u32, count) else null;
    defer if (masks) |table| a.free(table);
    const fp_masks = if (masks != null) try a.alloc(u16, count) else null;
    defer if (fp_masks) |table| a.free(table);
    if (masks) |table| {
        var any_profile = false;
        for (m.functions.items) |*f| {
            if (f.profile_count != 0) {
                any_profile = true;
                break;
            }
        }
        for (table, m.functions.items) |*mask, *f| {
            mask.* = full_abi | frequency.encodeMaskMeta(
                any_profile,
                f.profile_count,
                f.attrs.cold or f.attrs.noreturn_,
            );
        }
        @memset(fp_masks.?, full_fp_abi);
    }
    const order = try a.alloc(usize, count);
    defer a.free(order);
    const lease = if (parallel) work_pool.acquireSharedPool() catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.WorkerPoolUnavailable,
    } else null;
    defer if (lease) |owned| owned.release();
    const team = if (lease) |owned| owned.pool else null;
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
        .order = &.{},
        .lower = lower,
    };
    var first: usize = 0;
    for (m.functions.items, results, 0..) |*f, *r, i| {
        if (masks != null) r.is_leaf = Batch.leaf(f);
        if (masks == null or r.is_leaf) {
            order[first] = i;
            first += 1;
        }
    }
    batch.dispatch(a, team, order[0..first]);
    if (masks) |table| try batch.callers(a, team, order, table, fp_masks.?);

    // Worker completion order cannot change layout or error precedence.
    for (results) |result| {
        out.fn_frame_sizes.appendAssumeCapacity(try result.frame);
        const full_len = math.cast(u32, result.bytes.items.len) orelse return error.BranchOutOfRange;
        if (split_cold and result.cold_split_offset != 0) {
            assert(result.cold_split_offset < full_len);
            out.fn_byte_lens.appendAssumeCapacity(result.cold_split_offset);
        } else {
            assert(result.cold_split_offset == 0);
            out.fn_byte_lens.appendAssumeCapacity(full_len);
        }
    }
    var layout_arena = heap.ArenaAllocator.init(a);
    defer layout_arena.deinit();
    const layout_alloc = layout_arena.allocator();
    const layout_order = if (order_functions and !mode.isSfi() and count > 2)
        try fn_layout.order(layout_alloc, m, out.fn_byte_lens.items)
    else blk: {
        const seq = try layout_alloc.alloc(u32, count);
        for (seq, 0..) |*slot, i| slot.* = @intCast(i);
        break :blk seq;
    };
    out.fn_byte_offsets.items.len = count;
    var total: u32 = 0;
    for (layout_order) |id| {
        const hot_len = out.fn_byte_lens.items[id];
        const f = &m.functions.items[id];
        if (f.machine) |x| {
            total = math.cast(u32, mem.alignForward(u64, total, x.alignment)) orelse return error.BranchOutOfRange;
        } else if (!mode.isSfi() and hot_len != 0) {
            total = math.cast(u32, mem.alignForward(u64, total, 16)) orelse return error.BranchOutOfRange;
        }
        out.fn_byte_offsets.items[id] = total;
        total = math.add(u32, total, hot_len) catch return error.BranchOutOfRange;
    }
    const cold_offsets = try layout_alloc.alloc(u32, count);
    @memset(cold_offsets, 0);
    var cold_split_count: usize = 0;
    if (split_cold) {
        for (layout_order) |id| {
            const result = results[id];
            if (result.cold_split_offset == 0) continue;
            const full_len: u32 = @intCast(result.bytes.items.len);
            assert(result.cold_split_offset < full_len);
            const cold_len = full_len - result.cold_split_offset;
            if (cold_split_count == 0) {
                total = math.cast(u32, mem.alignForward(u64, total, 16)) orelse return error.BranchOutOfRange;
                out.cold_code_offset = total;
            }
            cold_offsets[id] = total;
            total = math.add(u32, total, cold_len) catch return error.BranchOutOfRange;
            cold_split_count += 1;
        }
    }
    if (store) |s| try s.capture(results);
    try out.bytes.ensureTotalCapacity(a, total);
    for (layout_order) |id| {
        const result = results[id];
        const base = out.fn_byte_offsets.items[id];
        const hot_len = out.fn_byte_lens.items[id];
        const split = result.cold_split_offset;
        const f = m.functions.items[id];
        if (f.machine) |machine| {
            assert(split == 0);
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
        while (out.bytes.items.len < base) out.bytes.appendAssumeCapacity(0x90);
        out.bytes.appendSliceAssumeCapacity(result.bytes.items[0..hot_len]);
        for (result.refs.items) |*ref| switch (ref.*) {
            inline else => |*p| {
                if (split != 0 and p.word_idx >= split) {
                    p.word_idx = cold_offsets[id] + (p.word_idx - split);
                } else {
                    p.word_idx += base;
                }
            },
        };
    }
    if (cold_split_count != 0) {
        while (out.bytes.items.len < out.cold_code_offset) out.bytes.appendAssumeCapacity(0x90);
        for (layout_order) |id| {
            const result = results[id];
            const split = result.cold_split_offset;
            if (split == 0) continue;
            assert(out.bytes.items.len == cold_offsets[id]);
            out.bytes.appendSliceAssumeCapacity(result.bytes.items[split..]);
        }
        for (layout_order) |id| {
            const result = results[id];
            const split = result.cold_split_offset;
            if (split == 0) continue;
            const hot_base = out.fn_byte_offsets.items[id];
            const cold_base = cold_offsets[id];
            for (result.split_branches.items) |br| {
                assert((br.disp_off < split) != (br.target_off < split));
                const final_disp = if (br.disp_off < split)
                    hot_base + br.disp_off
                else
                    cold_base + (br.disp_off - split);
                const final_target = if (br.target_off < split)
                    hot_base + br.target_off
                else
                    cold_base + (br.target_off - split);
                try patch(&out.bytes, @as(usize, final_disp) + 4, final_target);
            }
        }
    }
    const data_start = mem.alignForward(usize, out.bytes.items.len, m.rodata_alignment);
    while (out.bytes.items.len < data_start) try out.bytes.append(a, 0x90); // NOP
    out.code_len = math.cast(u32, data_start) orelse return error.BranchOutOfRange;
    if (m.rodata.items.len > math.maxInt(usize) - out.bytes.items.len) return error.RipOutOfRange;
    try out.bytes.appendSlice(a, m.rodata.items);
    for (results) |result| {
        for (result.refs.items) |ref| switch (ref) {
            .global => |p| try out.global_patches.append(a, p),
            .external => |p| {
                if (p.sym_id >= out.extern_syms.items.len) return error.UnsupportedOp;
                try out.extern_patches.append(a, p);
            },
            .call => |p| {
                if (p.callee >= count) return error.UnsupportedOp;
                try patch(&out.bytes, p.word_idx + 4, out.fn_byte_offsets.items[p.callee]);
            },
            .function => |p| {
                if (p.target_fn >= count) return error.UnsupportedOp;
                patch(&out.bytes, p.word_idx + 4, out.fn_byte_offsets.items[p.target_fn]) catch
                    return error.RipOutOfRange;
            },
            .data => |p| {
                if (p.rodata_offset > m.rodata.items.len) return error.RipOutOfRange;
                patch(&out.bytes, p.word_idx + 4, @as(usize, out.code_len) + p.rodata_offset) catch
                    return error.RipOutOfRange;
            },
        };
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
    var has_asm_cfi = false;
    for (m.functions.items) |f| {
        if (f.machine) |machine| {
            if (machine.cfi.len != 0) {
                has_asm_cfi = true;
                break;
            }
        }
    }
    if ((m.personality != null or has_asm_cfi) and mode == .native and count != 0) {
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
            try list.append(a, .{
                .start = start,
                .end = start + len,
                .frame = if (results[fn_id].unwinding) |*frame| frame else null,
                .landings = hot_landings,
            });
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
                const cold_len = @as(u32, @intCast(results[fn_id].bytes.items.len)) - split;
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
                try list.append(a, .{
                    .start = cold_start,
                    .end = cold_start + cold_len,
                    .frame = frame,
                    .landings = cold_landings,
                });
            }
        }
        for (1..list.items.len) |k| {
            assert(list.items[k].start >= list.items[k - 1].end);
            assert(list.items[k].end > list.items[k].start);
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
    if (comptime @import("builtin").cpu.arch == .x86_64) {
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

        if (comptime @import("builtin").cpu.arch == .x86_64 and @import("builtin").os.tag == .linux) {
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
