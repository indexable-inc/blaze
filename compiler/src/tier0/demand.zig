//! Demand lowering and fixed-module slot JIT. The arena owns the single MAP_JIT slab.
//! SlotTable publishes entry points into that same slab. The fixed module handles
//! relocations and rewrites BL sites so hot calls bypass even the slot load.
const std = @import("std");
const images = @import("../store/jit_image.zig");
const ipo = @import("../store/fn_summary.zig");
const arm = @import("../codegen/aarch64.zig").enc;
const types = @import("../codegen/aarch64/types.zig");
const lower = @import("../sema/lower.zig");
const jit = @import("../codegen/jit.zig");
const ssa = @import("../ir/ssa.zig");
const slots = @import("slot_table.zig");
const enc = @import("tier0_aarch64.zig").enc;
const Allocator = std.mem.Allocator;
const ItemId = lower.ItemId;
const parser = lower.parser;

/// Only synthetic array methods are owned. Other resolver tables are borrowed.
pub const Demand = struct {
    ws: *lower.workspace.Workspace,
    res: lower.resolve.ResolveResult,
    tc: *lower.typeck.TypeContext,
    opts: lower.LowerOptions,
    cloned: bool = false,
    out: *lower.LoweredModule = undefined,
    lowered_fn_count: usize = 0,

    pub fn deinit(self: *Demand, a: Allocator) void {
        if (self.cloned) self.res.items.deinit(a);
    }

    pub fn start(self: *Demand, gpa: Allocator) !lower.LoweredModule {
        var out: lower.LoweredModule = .{};
        errdefer out.deinit(gpa);
        const res = &self.res;
        const ws = self.ws;
        out.array_methods_start = res.items.len;
        try @import("../sema/lower/traits.zig").registerArrays(gpa, ws, res);
        self.cloned = res.items.len != out.array_methods_start;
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

        const item = main_item orelse return error.NoMain;
        const id = try lower.ensureMonoFn(gpa, ws, res, self.tc, &out, item, lower.typeck.TY_ERROR, @splat(lower.typeck.TY_ERROR));
        out.main_fn = id;
        out.entry_fn = id;
        try self.body(gpa, &out, id);
        return out;
    }

    fn body(self: *Demand, a: Allocator, out: *lower.LoweredModule, id: lower.FnId) !void {
        if (out.module.functions.items[id].blocks.items.len != 0) return;
        try @import("../sema/lower/core/driver.zig").lowerSingleFunction(a, self.ws, &self.res, self.tc, out, self.opts, id);
        if (out.module.functions.items[id].blocks.items.len == 0) return error.MissingBody;
        self.lowered_fn_count += 1;
    }

    fn request(ctx: *anyopaque, a: Allocator, id: lower.FnId) anyerror!void {
        const self: *Demand = @ptrCast(@alignCast(ctx));
        try self.body(a, self.out, id);
    }

    pub fn attach(self: *Demand, lazy: *jit.Lazy, out: *lower.LoweredModule) void {
        self.out = out;
        lazy.lowering = .{ .ctx = self, .request = request };
    }
};

extern "c" fn blaze_slot_enter() void;

comptime {
    if (jit.Lazy.supported_host) {
        @export(&compileOnDemand, .{ .name = "blaze_slot_resolve" });
        asm (
            \\.text
            \\.p2align 2
            \\.globl _blaze_slot_enter
            \\_blaze_slot_enter:
            \\ stp x29, x30, [sp, #-224]!
            \\ mov x29, sp
            \\ stp x0, x1, [sp, #16]
            \\ stp x2, x3, [sp, #32]
            \\ stp x4, x5, [sp, #48]
            \\ stp x6, x7, [sp, #64]
            \\ str x8, [sp, #80]
            \\ stp q0, q1, [sp, #96]
            \\ stp q2, q3, [sp, #128]
            \\ stp q4, q5, [sp, #160]
            \\ stp q6, q7, [sp, #192]
            \\ mov x0, x16
            \\ mov x1, x17
            \\ bl _blaze_slot_resolve
            \\ mov x16, x0
            \\ ldp q6, q7, [sp, #192]
            \\ ldp q4, q5, [sp, #160]
            \\ ldp q2, q3, [sp, #128]
            \\ ldp q0, q1, [sp, #96]
            \\ ldr x8, [sp, #80]
            \\ ldp x6, x7, [sp, #64]
            \\ ldp x4, x5, [sp, #48]
            \\ ldp x2, x3, [sp, #32]
            \\ ldp x0, x1, [sp, #16]
            \\ ldp x29, x30, [sp], #224
            \\ br x16
        );
    }
}

// Each 4-word stub reaches back to the pool with a signed imm19 word offset.
// Direct BL calls do not use the 12-bit x28 load of emitSlotCall.
const max_slots = (1 << 18) / 4;
fn literal(reg: u5, delta: i19) u32 {
    return 0x58000000 | (@as(u32, @as(u19, @bitCast(delta))) << 5) | reg;
}

fn compileOnDemand(engine: *LazyJitEngine, id: ssa.FnId) callconv(.c) usize {
    return engine.promote(id) catch |err| {
        // No error channel in a guest call. Never jump through a null target
        // or resume guest execution with a fabricated result.
        std.debug.print("blaze run: codegen failed for {s}: {s}\n", .{ engine.backend.module.functions.items[id].name, @errorName(err) });
        std.process.exit(1);
    };
}

pub const LazyJitEngine = struct {
    const Record = struct { summary: ipo.FnSummary, hash: [32]u8, key: ?[32]u8 = null };
    module: ssa.Module,
    backend: jit.Lazy,
    arena: jit.JitArena,
    table: slots.SlotTableJit,
    entry: ssa.FnId,
    cache: ?images.Store = null,
    records: std.AutoHashMapUnmanaged(ssa.FnId, Record) = .empty,
    cache_hits: usize = 0,
    promotions: usize = 0,
    data_start: usize = 0,
    speculative: @import("speculative_jit.zig").SpeculativeJit = .{},
    active_calls: usize = 0,
    lock: std.atomic.Mutex = .unlocked,

    /// On success takes ownership of module (allocated with a). Do not move
    /// the engine after init or destroy it while guest calls are in flight.
    pub fn init(self: *LazyJitEngine, a: Allocator, module: *ssa.Module, entry: ssa.FnId) !void {
        return self.initCached(a, module, entry, null);
    }

    pub fn initCached(self: *LazyJitEngine, a: Allocator, module: *ssa.Module, entry: ssa.FnId, cache: ?images.Store) !void {
        if (!jit.Lazy.supported_host) return error.UnsupportedPlatform;
        const n = module.functions.items.len;
        if (entry >= n) return error.InvalidSlot;
        if (n > max_slots) return error.TooManySlots;
        self.* = .{ .module = module.*, .backend = undefined, .arena = undefined, .table = undefined, .entry = entry, .cache = cache };
        var image = try self.backend.prepare(a, &self.module);
        defer image.deinit(a);
        errdefer self.backend.deinit();

        // Replace the default dynamic-module stubs before loading the image.
        // Fixed IDs allow a single shared pair of pointers for the whole slab.
        try image.words.resize(a, 4 + 4 * n);
        const stubs = image.words.items[4..];
        image.code_words = @intCast(image.words.items.len);
        std.mem.writeInt(usize, std.mem.sliceAsBytes(image.words.items)[0..8], @intFromPtr(self), .little);
        std.mem.writeInt(usize, std.mem.sliceAsBytes(image.words.items)[8..16], @intFromPtr(&blaze_slot_enter), .little);
        for (image.fn_byte_offsets.items, self.backend.slots.items, 0..) |*offset, slot, i| {
            offset.* = @intCast(16 + 16 * i);
            slot.stub = offset.*;
            const back: i19 = @intCast(-@as(i32, @intCast(offset.* / 4)));
            stubs[4 * i ..][0..4].* = .{
                literal(16, back), enc.movz(17, @intCast(i), 0),
                literal(15, back), enc.br(15),
            };
        }
        self.data_start = image.words.items.len * 4;
        const ro = module.rodata.items;
        if (ro.len > (96 << 20) - self.data_start) return error.BranchOutOfRange;
        try image.words.appendNTimes(a, 0, (ro.len + 3) / 4);
        const data = std.mem.sliceAsBytes(image.words.items)[self.data_start..];
        @memcpy(data[0..ro.len], ro);
        for (module.vtable_entries.items) |v| {
            if (v.callee >= n or @as(usize, v.rodata_offset) + 4 > ro.len) return error.InvalidSlot;
            const offset: i32 = @intCast(self.data_start + v.rodata_offset);
            std.mem.writeInt(i32, data[v.rodata_offset..][0..4], @as(i32, @intCast(image.fn_byte_offsets.items[v.callee])) - offset, .little);
        }
        for (module.extern_syms.items) |sym| {
            try image.extern_syms.ensureUnusedCapacity(a, 1);
            image.extern_syms.appendAssumeCapacity(try a.dupe(u8, sym));
        }
        self.arena = try self.backend.load(a, &image);
        errdefer self.arena.deinit();
        const pointers = try a.alloc(usize, n);
        errdefer a.free(pointers);
        const spans = try a.alloc(slots.SlotSpan, n);
        errdefer a.free(spans);
        // load already published the contiguous image and synchronized I-cache.
        self.backend.cursor = std.mem.alignForward(usize, image.words.items.len * 4, 16);
        self.table = .{ .allocator = a, .slots = pointers, .spans = spans, .slab = self.arena.mem, .cursor = self.backend.cursor };
        for (pointers, spans, image.fn_byte_offsets.items) |*ptr, *span, offset| {
            ptr.* = @intFromPtr(self.arena.mem.ptr) + offset;
            span.* = .{ .byte_offset = offset, .byte_len = 16, .version = 1 };
        }
        if (cache == null) _ = try self.promote(entry);
        module.* = .{};
    }

    pub fn deinit(self: *LazyJitEngine) void {
        self.speculative.deinit();
        const a = self.table.allocator;
        self.records.deinit(a);
        a.free(self.table.spans);
        a.free(self.table.slots);
        self.arena.deinit();
        self.backend.deinit();
        self.module.deinit(a);
        self.* = undefined;
    }

    pub fn initWarm(self: *LazyJitEngine, a: Allocator, module: *ssa.Module, entry: ssa.FnId, cache: images.Store, entries: []const ?images.FnEntry) !void {
        if (entries.len != module.functions.items.len or entry >= entries.len or entries[entry] == null) return error.InvalidSlot;
        try self.initCached(a, module, entry, cache);
        errdefer self.deinit();
        var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer scratch.deinit();
        for (entries, 0..) |item, id| if (item) |e| {
            _ = try self.publish(scratch.allocator(), @intCast(id), e, true);
            self.cache_hits += 1;
        };
    }

    fn record(self: *LazyJitEngine, id: ssa.FnId) !Record {
        const r = try self.records.getOrPut(self.table.allocator, id);
        if (!r.found_existing) {
            var summary = ipo.summarize(&self.module, &self.module.functions.items[id], &.{});
            summary.clobber_mask = 0x7ffff;
            r.value_ptr.* = .{ .summary = summary, .hash = ipo.summaryHash(summary) };
        }
        return r.value_ptr.*;
    }

    pub fn compiledKey(self: *LazyJitEngine, a: Allocator, id: ssa.FnId) ![32]u8 {
        const rec = try self.record(id);
        if (rec.key) |key| return key;
        const f = &self.module.functions.items[id];
        var hashes: std.ArrayList([32]u8) = .empty;
        defer hashes.deinit(a);
        for (f.insts.items(.op), f.insts.items(.aux)) |op, callee| {
            if (op != .call) continue;
            if (callee >= self.module.functions.items.len) return error.InvalidSlot;
            // Calls through the resolver always require the full ABI.
            try hashes.append(a, (try self.record(callee)).hash);
        }
        const key = ipo.compiledKey(rec.summary.fn_valid, hashes.items, 1, images.target_tag);
        self.records.getPtr(id).?.key = key;
        return key;
    }

    pub fn promote(self: *LazyJitEngine, id: ssa.FnId) !usize {
        while (!self.lock.tryLock()) std.atomic.spinLoopHint();
        defer self.lock.unlock();
        const version = self.table.spans[id].version;
        if (version == 3 or (version == 2 and self.cache == null)) return @atomicLoad(usize, &self.table.slots[id], .acquire);
        if (version == 2) return self.compile(id, true);
        var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer scratch.deinit();
        const a = scratch.allocator();
        if (self.cache) |store| {
            const key = try self.compiledKey(a, id);
            if (try store.loadFn(a, key)) |entry| {
                const addr = try self.publish(a, id, entry, true);
                self.cache_hits += 1;
                return addr;
            }
        }
        const addr = try self.compile(id, false);
        if (self.active_calls != 0) self.frontier(id);
        return addr;
    }

    pub fn promoteTier1(self: *LazyJitEngine, id: ssa.FnId) !void {
        if (id >= self.table.slots.len) return error.InvalidSlot;
        while (!self.lock.tryLock()) std.atomic.spinLoopHint();
        defer self.lock.unlock();
        if (self.table.spans[id].version != 3) _ = try self.compile(id, true);
    }
    fn compile(self: *LazyJitEngine, id: ssa.FnId, release: bool) !usize {
        var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer scratch.deinit();
        const a = scratch.allocator();
        if (release) {
            _ = try self.record(id);
            self.records.getPtr(id).?.key = null;
        }
        const key = if (release) try self.compiledKey(a, id) else @as([32]u8, @splat(0));
        const entry = try self.emit(a, id, release, key, if (release) (try self.record(id)).summary else .{});
        if (release) if (self.cache) |store| try store.saveFn(a, entry);
        const addr = try self.publish(a, id, entry, release);
        if (release) self.promotions += 1 else self.backend.count += 1;
        return addr;
    }

    // Only immutable module data and private scratch are used during emission.
    fn emit(self: *const LazyJitEngine, a: Allocator, id: ssa.FnId, release: bool, key: [32]u8, initial: ipo.FnSummary) !images.FnEntry {
        const original = &self.module.functions.items[id];
        var optimized: ssa.Function = undefined;
        if (release) {
            optimized = try @import("../ir/verify_packet.zig").cloneFunction(a, original);
            _ = try @import("../ir/opt.zig").optimizeFunc(a, &optimized);
        }
        var words: std.ArrayList(u32) = .empty;
        var calls: std.ArrayList(types.CallPatch) = .empty;
        var pointers: std.ArrayList(types.FnAddrPatch) = .empty;
        var constants: std.ArrayList(types.RodataPatch) = .empty;
        var globals: std.ArrayList(types.GlobalPatch) = .empty;
        var externs: std.ArrayList(types.ExternPatch) = .empty;
        const frame = try @import("../codegen/aarch64/function.zig").compileFunction(a, a, a, if (release) &optimized else original, .native, &.{}, &words, &calls, &pointers, &constants, &globals, &externs);
        var summary: ipo.FnSummary = .{};
        if (release) {
            summary = initial;
            // The emitter reserves NOPs for relocation. Scan equivalent zero
            // displacements so the summary includes the eventual BL and Rd writes
            // without baking process addresses into the persistent record.
            for (calls.items) |p| words.items[p.word_idx] = arm.bl(0);
            inline for (.{ pointers.items, constants.items, globals.items, externs.items }) |patches| {
                for (patches) |p| words.items[p.word_idx] = arm.movz(p.rd, 0, 0);
            }
            summary.clobber_mask = ipo.computeArm64ClobberMask(words.items);
        }
        return images.FnEntry{
            .compiled_key = key,
            .summary = summary,
            .frame_size = frame,
            .words = words.items,
            .calls = calls.items,
            .pointers = pointers.items,
            .constants = constants.items,
            .global_patches = globals.items,
            .extern_patches = externs.items,
            .extern_syms = self.module.extern_syms.items,
        };
    }

    // Snapshot metadata under the same lock as the resolver. Foreground
    // compilation may win while the worker emits or persists its candidate.
    pub fn speculate(self: *LazyJitEngine, id: ssa.FnId) !void {
        var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer scratch.deinit();
        const a = scratch.allocator();
        while (!self.lock.tryLock()) {
            if (self.speculative.stop.load(.acquire)) return;
            std.atomic.spinLoopHint();
        }
        const snapshot = blk: {
            defer self.lock.unlock();
            if (self.active_calls == 0 or id >= self.table.slots.len or self.table.spans[id].version != 1) return;
            const key = try self.compiledKey(a, id);
            break :blk .{ .key = key, .summary = (try self.record(id)).summary };
        };
        const cached = if (self.cache) |store| try store.loadFn(a, snapshot.key) else null;
        const entry = cached orelse blk: {
            if (self.speculative.stop.load(.acquire)) return;
            const result = try self.emit(a, id, true, snapshot.key, snapshot.summary);
            if (self.speculative.stop.load(.acquire)) return;
            if (self.cache) |store| try store.saveFn(a, result);
            break :blk result;
        };
        while (!self.lock.tryLock()) {
            if (self.speculative.stop.load(.acquire)) return;
            std.atomic.spinLoopHint();
        }
        defer self.lock.unlock();
        if (self.active_calls == 0 or self.speculative.stop.load(.acquire) or self.table.spans[id].version != 1) return;
        _ = try self.publish(a, id, entry, true);
        if (cached != null) self.cache_hits += 1 else self.promotions += 1;
        if (self.cache == null) self.backend.count += 1;
    }

    fn relative(words: []u32, base: usize, p: anytype, target: usize) void {
        const pages = @as(i64, @intCast(target >> 12)) - @as(i64, @intCast((base + 4 * p.word_idx) >> 12));
        words[p.word_idx] = arm.adrp(p.rd, @intCast(pages));
        words[p.word_idx + 1] = arm.addImm(p.rd, p.rd, @truncate(target), false);
    }

    fn absolute(words: []u32, p: anytype, target: usize) void {
        words[p.word_idx] = arm.movz(p.rd, @truncate(target), 0);
        inline for (1..4) |i| words[p.word_idx + i] = arm.movk(p.rd, @truncate(target >> (16 * i)), i);
    }

    extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
    extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;

    fn branch(site: usize, target: usize) i26 {
        return @intCast(@divExact(@as(i64, @intCast(target)) - @as(i64, @intCast(site)), 4));
    }

    fn patch(self: *LazyJitEngine, site: usize, word: u32) void {
        if (!jit.Lazy.supported_host) unreachable;
        const ptr: *u32 = @ptrCast(@alignCast(&self.table.slab[site]));
        pthread_jit_write_protect_np(0);
        @atomicStore(u32, ptr, word, .release);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(ptr, 4);
    }
    fn publish(self: *LazyJitEngine, a: Allocator, id: ssa.FnId, entry: images.FnEntry, release: bool) !usize {
        const base = self.table.cursor;
        if (base > self.table.slab.len or entry.words.len > (self.table.slab.len - base) / 4) return error.SlabFull;
        const words = try a.dupe(u32, entry.words);
        const all = self.backend.slots.items;
        const slot = all[id];
        const final = release or self.cache == null;
        for (entry.pointers) |p| {
            if (p.target_fn >= all.len) return error.InvalidSlot;
            relative(words, base, p, all[p.target_fn].stub);
        }
        for (entry.constants) |p| {
            if (p.rodata_offset > self.module.rodata.items.len) return error.InvalidRodata;
            relative(words, base, p, self.data_start + p.rodata_offset);
        }
        for (entry.global_patches) |p| {
            if (p.offset > self.backend.globals.len - 64) return error.InvalidGlobal;
            absolute(words, p, @intFromPtr(self.backend.globals.ptr) + p.offset);
        }
        for (entry.extern_patches) |p| {
            if (p.sym_id >= self.backend.externs.len or !std.mem.eql(u8, entry.extern_syms[p.sym_id], self.module.extern_syms.items[p.sym_id])) return error.InvalidExtern;
            absolute(words, p, self.backend.externs[p.sym_id]);
        }
        // Failed speculation must never leave a patch site pointing into
        // an uncommitted range that the next publication will reuse.
        var registered: usize = 0;
        errdefer for (entry.calls[0..registered]) |p| {
            const callers = &all[p.callee].callers;
            while (callers.items.len != 0 and callers.items[callers.items.len - 1] >= base) {
                _ = callers.pop();
            }
        };
        for (entry.calls) |p| {
            if (p.callee >= all.len) return error.InvalidSlot;
            const callee = all[p.callee];
            const site = base + p.word_idx * 4;
            const target = if (final and p.callee == id) base else callee.body orelse blk: {
                try callee.callers.append(self.table.allocator, @intCast(site));
                break :blk callee.stub;
            };
            registered += 1;
            words[p.word_idx] = arm.bl(branch(site, target));
        }
        const change = try self.table.publishSlot(id, words);
        self.backend.cursor = self.table.cursor;
        if (release) {
            self.table.spans[id].version = 3;
            if (self.records.getPtr(id)) |rec| {
                rec.summary = entry.summary;
                rec.hash = ipo.summaryHash(entry.summary);
            }
        }
        if (final) {
            slot.body = base;
            self.patch(slot.stub, arm.b(branch(slot.stub, base)));
            for (slot.callers.items) |site| self.patch(site, arm.bl(branch(site, base)));
            slot.callers.clearAndFree(self.table.allocator);
        } else {
            // Keep the resolver on the second invocation. The first caller
            // receives its cold body directly through blaze_slot_enter.
            @atomicStore(usize, &self.table.slots[id], change.old_addr, .release);
        }
        return change.new_addr;
    }

    fn frontier(self: *LazyJitEngine, id: ssa.FnId) void {
        const f = &self.module.functions.items[id];
        for (f.insts.items(.op), f.insts.items(.aux)) |op, callee| {
            if (op != .call or callee >= self.table.spans.len or self.table.spans[callee].version != 1) continue;
            if (self.speculative.thread == null) self.speculative.start(self) catch |err| {
                std.log.warn("starting speculative JIT: {s}", .{@errorName(err)});
                return;
            };
            self.speculative.enqueue(callee);
        }
    }

    pub fn beginCall(self: *LazyJitEngine) void {
        while (!self.lock.tryLock()) std.atomic.spinLoopHint();
        defer self.lock.unlock();
        self.active_calls += 1;
        // Uncached engines compile the entry eagerly during init.
        if (self.cache == null and self.active_calls == 1) self.frontier(self.entry);
    }

    pub fn endCall(self: *LazyJitEngine) void {
        while (!self.lock.tryLock()) std.atomic.spinLoopHint();
        defer self.lock.unlock();
        // Close publication before run_cmd snapshots spans and the lazy
        // index. Private emission may finish without delaying this return.
        self.active_calls -= 1;
    }

    pub fn call(self: *const LazyJitEngine, arg: u64) !u64 {
        // init pins a mutable engine. CLI invoke borrows a const handle,
        // just as the machine-code resolver does via its embedded pointer.
        const engine = @constCast(self);
        engine.beginCall();
        defer engine.endCall();
        return self.table.call1(self.entry, arg);
    }
};

test "tier0. persistent second-call Tier-1 promotion and fresh slab reload" {
    if (!jit.Lazy.supported_host) return error.SkipZigTest;
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const a = t.allocator;
    for (0..2) |run| {
        var m: ssa.Module = .{};
        defer m.deinit(a);
        var b = try ssa.SsaBuilder.init(a, "inc", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        try b.ret(try b.add(try b.param(0), try b.constU64(1)));
        _ = try m.addFunction(a, try b.finish());
        var engine: LazyJitEngine = undefined;
        try engine.initCached(a, &m, 0, .{ .dir = dir.dir, .io = t.io });
        defer engine.deinit();
        try t.expectEqual(42, try engine.call(41));
        try t.expectEqual(run, engine.cache_hits);
        try t.expectEqual(1 - run, engine.backend.count);
        try t.expectEqual(9, try engine.call(8));
        try t.expectEqual(1 - run, engine.promotions);
        try t.expectEqual(3, engine.table.spans[0].version);
        try t.expectEqual(2, try engine.call(1));
    }
}
