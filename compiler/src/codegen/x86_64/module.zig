const std = @import("std");
const general = @import("../../fast/general.zig").general;
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const common = @import("../common.zig");
const saved = @import("../native_store.zig");
const tables = @import("../unwind_tables.zig");
const work_pool = @import("../../fast/work_pool.zig");
const x86 = @import("../x86_64.zig");
const CodegenMode = x86.CodegenMode;
const CodegenError = x86.CodegenError;

pub const CompiledModule = struct {
    bytes: std.ArrayListUnmanaged(u8) = .empty,
    code_len: u32 = 0,
    fn_byte_offsets: std.ArrayListUnmanaged(u32) = .empty,
    fn_byte_lens: std.ArrayListUnmanaged(u32) = .empty,
    fn_frame_sizes: std.ArrayListUnmanaged(u32) = .empty,
    /// One for each function, or none at all. The caller keeps them.
    names: []const []const u8 = &.{},
    /// What the image loads besides what its imports name: paths for macOS, and for Linux files of
    /// `fast/system_libraries.zig`, of which it names those that it uses. The caller keeps them.
    libraries: []const []const u8 = &.{},
    // Embedders can supply borrowed initializers for externally laid out globals.
    globals: []const u8 = &.{},
    globals_alignment: u32 = 1,
    owned_globals: []u8 = &.{},
    threads: ssa.Threads = .{},
    sections: []const ssa.Section = &.{},
    global_patches: std.ArrayListUnmanaged(common.GlobalPatch) = .empty,
    extern_patches: std.ArrayListUnmanaged(common.ExternPatch) = .empty,
    extern_syms: std.ArrayListUnmanaged([]u8) = .empty,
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

const Bytes = std.ArrayListUnmanaged(u8);
// The patch index counts output elements (bytes here, u32 words on Arm).
// For rel32 it names the first byte of the displacement, for a thread-local the first byte of `thread_site`.
pub const Relocation = union(enum) { call: common.CallPatch, function: common.FnAddrPatch, data: common.RodataPatch, global: common.GlobalPatch, external: common.ExternPatch };

// x86 measures rel32 from the end of the instruction, including its displacement.
pub fn patch(b: *Bytes, end: usize, target: usize) CodegenError!void {
    if (end < 4 or end > b.items.len) return error.BranchOutOfRange;
    const delta = @as(i128, target) - @as(i128, end);
    const rel = std.math.cast(i32, delta) orelse return error.BranchOutOfRange;
    std.mem.writeInt(i32, b.items[end - 4 ..][0..4], rel, .little);
}

pub const FunctionCode = struct {
    bytes: Bytes = .empty,
    refs: std.ArrayListUnmanaged(Relocation) = .empty,
    landings: std.ArrayListUnmanaged(common.Landing) = .empty,
    frame: CodegenError!u32 = undefined,
    unwinding: ?tables.Frame = null,

    pub const Saved = struct {
        bytes: []u8,
        refs: []Relocation,
        landings: []common.Landing,
        frame: u32,
        unwinding: ?saved.Frame,

        pub fn rebind(x: Saved, f: *const ssa.Function) bool {
            for (x.refs) |*ref| {
                if (ref.* == .call and !ref.call.rebind(f)) return false;
            }
            return true;
        }
    };

    pub fn digest(r: *const FunctionCode, h: *std.hash.Wyhash) void {
        h.update(r.bytes.items);
        for (r.refs.items) |ref| switch (ref) {
            .call => {},
            inline else => |p| std.hash.autoHash(h, p),
        };
        for (r.landings.items) |l| std.hash.autoHash(h, l);
    }

    pub fn alike(x: *const FunctionCode, y: *const FunctionCode) bool {
        if (!std.mem.eql(u8, x.bytes.items, y.bytes.items) or x.refs.items.len != y.refs.items.len) return false;
        for (x.refs.items, y.refs.items) |p, q| {
            if (p == .call and q == .call) {
                if (!p.call.alike(q.call)) return false;
            } else if (!std.meta.eql(p, q)) return false;
        }
        return common.equal(x.landings.items, y.landings.items) and tables.Frame.same(&x.unwinding, &y.unwinding);
    }

    pub fn callees(r: *const FunctionCode) Ids(.call, "callee") {
        return .{ .refs = r.refs.items };
    }

    pub fn named(r: *const FunctionCode) Ids(.function, "target_fn") {
        return .{ .refs = r.refs.items };
    }

    /// The functions in the references of one kind, for `fold.zig`.
    fn Ids(comptime kind: std.meta.Tag(Relocation), comptime name: []const u8) type {
        return struct {
            refs: []const Relocation,

            pub fn next(it: *@This()) ?ssa.FnId {
                while (it.refs.len != 0) {
                    const ref = it.refs[0];
                    it.refs = it.refs[1..];
                    if (ref == kind) return @field(@field(ref, @tagName(kind)), name);
                }
                return null;
            }
        };
    }

    pub fn save(r: *const FunctionCode, size: u32) Saved {
        return .{ .bytes = r.bytes.items, .refs = r.refs.items, .landings = r.landings.items, .frame = size, .unwinding = saved.Frame.of(&r.unwinding) };
    }

    pub fn restore(r: *FunctionCode, x: Saved) void {
        r.* = .{ .bytes = .fromOwnedSlice(x.bytes), .refs = .fromOwnedSlice(x.refs), .landings = .fromOwnedSlice(x.landings), .frame = x.frame, .unwinding = if (x.unwinding) |u| u.unpack() else null };
    }
};

const CompileFn = *const fn (Allocator, *const ssa.Function, CodegenMode, *FunctionCode, ?*@import("../../ir/explain.zig").Trace) CodegenError!u32;
const Batch = struct {
    module: *const ssa.Module,
    mode: CodegenMode,
    results: []FunctionCode,
    order: []usize,
    lower: CompileFn,
    store: ?*saved.Store,

    fn heavier(m: *const ssa.Module, i: usize, j: usize) bool {
        return m.functions.items[i].insts.len > m.functions.items[j].insts.len;
    }
    fn run(self: *const Batch, job: usize, _: *work_pool.WorkerCtx) void {
        self.emit(general, self.order[job]);
    }
    fn emit(self: *const Batch, a: Allocator, i: usize) void {
        const result = &self.results[i];
        if (self.module.functions.items[i].absent()) {
            result.frame = 0;
            return;
        }
        if (self.store) |store| {
            const found = store.take(a, i, &self.module.functions.items[i], null, result) catch |err| {
                result.frame = err;
                return;
            };
            if (found) return;
        }
        result.frame = self.lower(a, &self.module.functions.items[i], self.mode, result, @import("../../ir/explain.zig").Trace.get(self.module, i));
        // Windows raises structured exceptions, for which nothing writes tables yet.
        if (result.landings.items.len != 0 and (self.module.personality == null or self.mode != .native)) result.frame = if (result.frame) |_| error.NoUnwindTables else |err| err;
    }
};

/// Makes the references to what the module itself defines direct: `mov rax, [rip + slot]` becomes a `lea`, and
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
        } else if (!called and std.mem.eql(u8, before, "\x48\x8b\x05")) {
            before[1] = 0x8D;
        } else return error.UnsupportedOp;
        switch (place) {
            .import => unreachable,
            .code => |at| patch(&out.bytes, p.word_idx + 4, at) catch return error.RipOutOfRange,
            .global => |at| try out.global_patches.append(a, .{ .word_idx = p.word_idx, .target = .{ .global = at }, .rd = 0 }),
        }
    }
    out.extern_patches.items.len = kept;
}

pub fn compile(a: Allocator, m: *const ssa.Module, mode: CodegenMode, lower: CompileFn, store: ?*saved.Store) CodegenError!CompiledModule {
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
    const parallel = count >= 8;
    const backing = if (parallel) general else a;
    const results = try a.alloc(FunctionCode, count);
    defer a.free(results);
    @memset(results, .{});
    defer for (results) |*result| {
        result.bytes.deinit(backing);
        result.refs.deinit(backing);
        result.landings.deinit(backing);
    };
    const order = try a.alloc(usize, if (parallel) count else 0);
    defer a.free(order);
    const batch: Batch = .{ .store = store, .module = m, .mode = mode, .results = results, .order = order, .lower = lower };
    if (parallel) {
        for (order, 0..) |*idx, i| idx.* = i;
        std.mem.sortUnstable(usize, order, m, Batch.heavier);
        const lease = work_pool.acquireSharedPool() catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.WorkerPoolUnavailable,
        };
        defer lease.release();
        lease.pool.parallelForLpt(count, &batch, Batch.run);
    } else for (0..count) |i| batch.emit(a, i);

    // Worker completion order cannot change layout or error precedence.
    var total: u32 = 0;
    for (results) |*result| out.fn_frame_sizes.appendAssumeCapacity(try result.frame);
    if (store) |s| try s.capture(results);
    const code = try @import("../fold.zig").run(FunctionCode, a, m, results);
    defer a.free(code);
    // A function that uses the code of another one stays without any, like one that nothing calls.
    for (results, code, 0..) |*result, other, i| if (other != i) {
        result.bytes.clearRetainingCapacity();
        result.refs.clearRetainingCapacity();
        result.landings.clearRetainingCapacity();
    };
    for (results, m.functions.items) |result, *f| {
        if (f.machine) |x| total = std.math.cast(u32, std.mem.alignForward(u64, total, x.alignment)) orelse return error.BranchOutOfRange;
        out.fn_byte_offsets.appendAssumeCapacity(total);
        const len = std.math.cast(u32, result.bytes.items.len) orelse return error.BranchOutOfRange;
        total = std.math.add(u32, total, len) catch return error.BranchOutOfRange;
        out.fn_byte_lens.appendAssumeCapacity(len);
    }
    try out.bytes.ensureTotalCapacity(a, total);
    for (results, out.fn_byte_offsets.items, m.functions.items) |result, base, f| {
        if (f.machine) |machine| for (machine.fields) |field| {
            var p = field;
            if (!p.data) p.at = std.math.add(u32, base, p.at) catch return error.RipOutOfRange;
            if (p.target == .code) p.target.code = std.math.add(u32, base, p.target.code) catch return error.RipOutOfRange;
            if (p.target == .symbol and p.target.symbol >= out.extern_syms.items.len) return error.UnsupportedOp;
            try out.fields.append(a, p);
        };
        while (out.bytes.items.len < base) out.bytes.appendAssumeCapacity(0x90);
        out.bytes.appendSliceAssumeCapacity(result.bytes.items);
        for (result.refs.items) |*ref| switch (ref.*) {
            inline else => |*p| p.word_idx += base,
        };
    }
    const data_start = std.mem.alignForward(usize, out.bytes.items.len, m.rodata_alignment);
    while (out.bytes.items.len < data_start) try out.bytes.append(a, 0x90); // NOP
    out.code_len = std.math.cast(u32, data_start) orelse return error.BranchOutOfRange;
    if (m.rodata.items.len > std.math.maxInt(usize) - out.bytes.items.len) return error.RipOutOfRange;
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
                try patch(&out.bytes, p.word_idx + 4, out.fn_byte_offsets.items[code[p.callee]]);
            },
            .function => |p| {
                if (p.target_fn >= count) return error.UnsupportedOp;
                patch(&out.bytes, p.word_idx + 4, out.fn_byte_offsets.items[p.target_fn]) catch return error.RipOutOfRange;
            },
            .data => |p| {
                if (p.rodata_offset > m.rodata.items.len) return error.RipOutOfRange;
                patch(&out.bytes, p.word_idx + 4, @as(usize, out.code_len) + p.rodata_offset) catch return error.RipOutOfRange;
            },
        };
    }
    const pointers = try a.alloc(common.DataPointer, m.data_pointers.items.len);
    out.data_pointers = pointers;
    for (pointers, m.data_pointers.items) |*to, from| to.* = .{ .at = from.at, .target = switch (from.target) {
        .rodata => |offset| .{ .image = std.math.add(u32, out.code_len, offset) catch return error.RipOutOfRange },
        .global => |offset| .{ .global = offset },
        .external => |place| .{ .external = place },
        .function => |id| .{ .image = if (id < count) out.fn_byte_offsets.items[id] else return error.UnsupportedOp },
    } };
    if (m.definitions.items.len != 0) {
        const settled = try common.Settled.init(a, m.definitions.items, &out.extern_syms, out.fn_byte_offsets.items);
        defer a.free(settled.places);
        settled.pointers(pointers);
        for (out.fields.items) |*p| if (p.target == .symbol) {
            p.target = switch (settled.places[p.target.symbol]) {
                .import => |i| .{ .symbol = i },
                .code => |at| .{ .code = at },
                .global => |at| .{ .global = at },
            };
        };
        try settle(&out, a, settled);
    }
    // Vtable entries hold signed offsets relative to the slot itself.
    const rodata = out.bytes.items[out.code_len..];
    for (m.vtable_entries.items) |slot| {
        if (slot.callee >= count or slot.rodata_offset > rodata.len or rodata.len - slot.rodata_offset < 4) return error.UnsupportedOp;
        const delta = @as(i64, out.fn_byte_offsets.items[code[slot.callee]]) - out.code_len - slot.rodata_offset;
        std.mem.writeInt(i32, rodata[slot.rodata_offset..][0..4], std.math.cast(i32, delta) orelse return error.RipOutOfRange, .little);
    }
    if (m.personality) |id| if (mode == .native and count != 0) {
        if (id >= count) return error.UnsupportedOp;
        var list: std.ArrayList(tables.Function) = try .initCapacity(a, count);
        defer list.deinit(a);
        for (results, out.fn_byte_offsets.items, out.fn_byte_lens.items) |*r, start, len| if (len != 0) list.appendAssumeCapacity(.{
            .start = start,
            .end = start + len,
            .frame = if (r.unwinding) |*frame| frame else null,
            .landings = r.landings.items,
        });
        const functions = list.items;
        out.unwind = tables.write(a, &out.bytes, 0, .x86_64, out.fn_byte_offsets.items[id], functions) catch |err| return switch (err) {
            error.InvalidLanding => error.WrongAllocation,
            else => |e| e,
        };
    };
    return out;
}
