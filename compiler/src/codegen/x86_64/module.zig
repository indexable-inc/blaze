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

pub const FunctionCode = struct {
    bytes: Bytes = .empty,
    refs: ArrayListUnmanaged(Relocation) = .empty,
    landings: ArrayListUnmanaged(common.Landing) = .empty,
    frame: CodegenError!u32 = undefined,
    unwinding: ?tables.Frame = null,
    is_leaf: bool = true,
    clobber_mask: u32 = 0,
    fp_clobber_mask: u16 = 0,

    pub const Saved = struct {
        bytes: []u8,
        refs: []Relocation,
        landings: []common.Landing,
        frame: u32,
        unwinding: ?saved.Frame,
        mask: u32,
        fp_mask: u16,

        pub fn rebind(x: Saved, f: *const ssa.Function) bool {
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
        return .{
            .bytes = r.bytes.items,
            .refs = r.refs.items,
            .landings = r.landings.items,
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

const CompileFn = *const fn (
    Allocator,
    *const ssa.Function,
    CodegenMode,
    CpuFeatures,
    ?[]const u32,
    ?[]const u16,
    *FunctionCode,
    ?*@import("../../ir/explain.zig").Trace,
) CodegenError!u32;
const Batch = struct {
    module: *const ssa.Module,
    mode: CodegenMode,
    cpu: CpuFeatures,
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

    /// What a callee loses is known now. Whether it is rare was known before.
    fn learn(mask: *u32, fp_mask: *u16, result: *const FunctionCode) void {
        mask.* = (mask.* & frequency.rare) | result.clobber_mask;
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
            const found = store.take(a, i, f, self.masks, self.fp_masks, result) catch |err| {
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
/// `call [rip + slot]` a call with a prefix that means nothing to it.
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
        if (p.word_idx < 3) return error.UnsupportedOp;
        const before = out.bytes.items[p.word_idx - 3 ..][0..3];
        const called = before[1] == 0xFF and before[2] == 0x15;
        if (called and place == .code) {
            before[1..3].* = .{ 0x67, 0xE8 };
        } else if (!called and (before[0] & 0xfb) == 0x48 and before[1] == 0x8b and (before[2] & 0xc7) == 0x05) {
            before[1] = 0x8D;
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
    return compileImpl(true, a, m, mode, cpu, lower, store, false);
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
    return compileImpl(true, a, m, mode, cpu, lower, store, order_functions);
}

pub fn compileFullAbi(
    a: Allocator,
    m: *const ssa.Module,
    mode: CodegenMode,
    lower: CompileFn,
) CodegenError!CompiledModule {
    return compileImpl(false, a, m, mode, .{}, lower, null, false);
}

fn compileImpl(
    comptime ipra: bool,
    a: Allocator,
    m: *const ssa.Module,
    mode: CodegenMode,
    cpu: CpuFeatures,
    lower: CompileFn,
    store: ?*saved.Store,
    order_functions: bool,
) CodegenError!CompiledModule {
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
    };
    const full_abi = fullCallerSaved(mode);
    const full_fp_abi = fullFpCallerSaved(mode);
    const masks = if (ipra and !mode.isSfi() and count != 0) try a.alloc(u32, count) else null;
    defer if (masks) |table| a.free(table);
    const fp_masks = if (masks != null) try a.alloc(u16, count) else null;
    defer if (fp_masks) |table| a.free(table);
    if (masks) |table| {
        for (table, m.functions.items) |*mask, *f| {
            mask.* = full_abi | if (f.attrs.cold or f.attrs.noreturn_) frequency.rare else 0;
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
        const len = math.cast(u32, result.bytes.items.len) orelse return error.BranchOutOfRange;
        out.fn_byte_lens.appendAssumeCapacity(len);
    }
    var layout_arena = heap.ArenaAllocator.init(a);
    defer layout_arena.deinit();
    const layout_order = if (order_functions and !mode.isSfi() and count > 2)
        try fn_layout.order(layout_arena.allocator(), m, out.fn_byte_lens.items)
    else blk: {
        const seq = try layout_arena.allocator().alloc(u32, count);
        for (seq, 0..) |*slot, i| slot.* = @intCast(i);
        break :blk seq;
    };
    out.fn_byte_offsets.items.len = count;
    var total: u32 = 0;
    for (layout_order) |id| {
        const result = results[id];
        const f = &m.functions.items[id];
        if (f.machine) |x| {
            total = math.cast(u32, mem.alignForward(u64, total, x.alignment)) orelse return error.BranchOutOfRange;
        } else if (!mode.isSfi() and result.bytes.items.len != 0) {
            total = math.cast(u32, mem.alignForward(u64, total, 16)) orelse return error.BranchOutOfRange;
        }
        out.fn_byte_offsets.items[id] = total;
        total = math.add(u32, total, out.fn_byte_lens.items[id]) catch return error.BranchOutOfRange;
    }
    if (store) |s| try s.capture(results);
    try out.bytes.ensureTotalCapacity(a, total);
    for (layout_order) |id| {
        const result = results[id];
        const base = out.fn_byte_offsets.items[id];
        const f = m.functions.items[id];
        if (f.machine) |machine| {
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
        out.bytes.appendSliceAssumeCapacity(result.bytes.items);
        for (result.refs.items) |*ref| switch (ref.*) {
            inline else => |*p| p.word_idx += base,
        };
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
        var list: std.ArrayList(tables.Function) = try .initCapacity(a, count);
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
            try list.append(a, .{
                .start = start,
                .end = start + len,
                .frame = if (results[fn_id].unwinding) |*frame| frame else null,
                .landings = results[fn_id].landings.items,
            });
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
