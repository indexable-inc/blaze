//! Demand lowering and fixed-module slot JIT. The arena owns the single MAP_JIT slab.
//! SlotTable publishes entry points into that same slab. Lazy.promote handles
//! relocations and rewrites BL sites so hot calls bypass even the slot load.
const std = @import("std");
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
    module: ssa.Module,
    backend: jit.Lazy,
    arena: jit.JitArena,
    table: slots.SlotTableJit,
    entry: ssa.FnId,
    lock: std.atomic.Mutex = .unlocked,

    /// On success takes ownership of module (allocated with a). Do not move
    /// the engine after init or destroy it while guest calls are in flight.
    pub fn init(self: *LazyJitEngine, a: Allocator, module: *ssa.Module, entry: ssa.FnId) !void {
        if (!jit.Lazy.supported_host) return error.UnsupportedPlatform;
        const n = module.functions.items.len;
        if (entry >= n) return error.InvalidSlot;
        if (n > max_slots) return error.TooManySlots;
        self.* = .{ .module = module.*, .backend = undefined, .arena = undefined, .table = undefined, .entry = entry };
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
        self.arena = try self.backend.load(a, &image);
        errdefer self.arena.deinit();
        const pointers = try a.alloc(usize, n);
        errdefer a.free(pointers);
        const spans = try a.alloc(slots.SlotSpan, n);
        errdefer a.free(spans);
        // load already published the contiguous image and synchronized I-cache.
        self.backend.cursor = self.arena.code_bytes;
        self.table = .{ .allocator = a, .slots = pointers, .spans = spans, .slab = self.arena.mem, .cursor = self.backend.cursor };
        for (pointers, spans, image.fn_byte_offsets.items) |*ptr, *span, offset| {
            ptr.* = @intFromPtr(self.arena.mem.ptr) + offset;
            span.* = .{ .byte_offset = offset, .byte_len = 16, .version = 1 };
        }
        _ = try self.promote(entry);
        module.* = .{};
    }

    pub fn deinit(self: *LazyJitEngine) void {
        const a = self.table.allocator;
        a.free(self.table.spans);
        a.free(self.table.slots);
        self.arena.deinit();
        self.backend.deinit();
        self.module.deinit(a);
        self.* = undefined;
    }

    fn promote(self: *LazyJitEngine, id: ssa.FnId) !usize {
        while (!self.lock.tryLock()) std.atomic.spinLoopHint();
        defer self.lock.unlock();
        const span = &self.table.spans[id];
        const target = &self.table.slots[id];
        if (span.version == 2) return @atomicLoad(usize, target, .acquire);
        // promote already toggles W^X, synchronizes I-cache and patches
        // callers. Publishing again via publishSlot would copy PC-relative code.
        const base = self.backend.cursor;
        try self.backend.promote(id);
        self.table.cursor = self.backend.cursor;
        span.* = .{ .byte_offset = base, .byte_len = self.table.cursor - base, .version = 2 };
        const addr = @intFromPtr(self.table.slab.ptr) + base;
        @atomicStore(usize, target, addr, .release);
        return addr;
    }

    pub fn call(self: *const LazyJitEngine, arg: u64) !u64 {
        return self.table.call1(self.entry, arg);
    }
};
