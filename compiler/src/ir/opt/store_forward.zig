const ssa = @import("../ssa/mod.zig");
const std = @import("std");
const Allocator = std.mem.Allocator;
const l1 = @import("../../l1_frontier.zig");
const Inst = ssa.Inst;
const Function = ssa.Function;
const ValueId = ssa.ValueId;
const NONE = ssa.NONE;

const StoreKey = struct { slot: ValueId, off: u32 };
const StoreVal = struct { width: u8, val: ValueId, gen: u32 };

pub const StoreTable = struct {
    allocator: Allocator,
    local: l1.DenseBitset,
    slot_has_narrow: l1.DenseBitset,
    func: *Function,
    is_const: l1.DenseBitset,
    const_val: []u64,
    canonical: []ValueId,
    entries: std.AutoHashMapUnmanaged(StoreKey, StoreVal) = .empty,
    escaping_gen: u32 = 1,
    pending: [8]ValueId = undefined,
    count: u8 = 0,

    pub fn clear(self: *StoreTable) void {
        std.debug.assert(self.count == 0);
        // Avoid clearing a giant block's backing array for every tiny successor.
        if (self.entries.capacity() > 256) {
            self.entries.deinit(self.allocator);
            self.entries = .empty;
        } else {
            self.entries.clearRetainingCapacity();
        }
        self.escaping_gen = 1;
    }

    pub fn invalidate(self: *StoreTable) void {
        // Each invalidation consumes at least one instruction in this u32 block.
        self.escaping_gen += 1;
    }

    pub fn get(self: *const StoreTable, slot: ValueId, off: u32, width: u8) ?ValueId {
        const e = self.entries.get(.{ .slot = slot, .off = off }) orelse return null;
        if (e.width != width or (e.gen != NONE and e.gen != self.escaping_gen)) return null;
        return e.val;
    }

    fn record(self: *StoreTable, i: ValueId, width: u8) !void {
        const inst = self.func.insts.get(i);
        const slot = inst.lhs;
        if (slot >= self.func.insts.len or self.func.insts.items(.op)[slot] != .stack_alloc)
            return self.invalidate();

        const off = inst.aux;
        if (width != 8 or off & 7 != 0 or self.slot_has_narrow.get(slot)) {
            self.slot_has_narrow.set(slot);
            // Inclusive endpoints keep the last representable offset in range.
            var start = off -| 7;
            const last = off +| (width - 1);
            while (true) : (start += 1) {
                const key = StoreKey{ .slot = slot, .off = start };
                if (self.entries.get(key)) |old| {
                    if (@as(u64, start) + old.width > off) _ = self.entries.remove(key);
                }
                if (start == last) break;
            }
        }
        try self.entries.put(self.allocator, .{ .slot = slot, .off = off }, .{
            .width = width,
            .val = inst.rhs,
            .gen = if (self.local.get(slot)) NONE else self.escaping_gen,
        });
    }

    pub fn store(self: *StoreTable, i: ValueId, width: u8) !void {
        const inst = self.func.insts.get(i);
        if (width != 1 or !self.is_const.get(inst.rhs)) {
            try self.flush();
            return self.record(i, width);
        }
        if (self.count != 0) {
            const first = self.func.insts.get(self.pending[0]);
            if (inst.lhs != first.lhs or inst.aux != @as(u64, first.aux) + self.count)
                try self.flush();
        }
        self.pending[self.count] = i;
        self.count += 1;
        if (self.count == 8) try self.flush();
    }

    pub fn flush(self: *StoreTable) !void {
        if (self.count == 0) return;
        const ids = self.pending[0..self.count];
        const width: u8 = if (self.count == 8) 8 else if (self.count >= 4) 4 else 0;
        if (width != 0) {
            const insts = &self.func.insts;
            const first = insts.get(ids[0]);
            var bits: u64 = 0;
            for (ids[0..width], 0..) |id, k| {
                const byte = self.const_val[insts.items(.rhs)[id]] & 0xff;
                bits |= byte << @intCast(k * 8);
            }
            for (ids[0 .. width - 2]) |id| insts.set(id, .{ .op = .nop, .ty = .void });
            const value = ids[width - 2];
            const dest = ids[width - 1];
            insts.set(value, Inst.makeConst(.u64, bits));
            self.canonical[value] = value;
            self.is_const.set(value);
            self.const_val[value] = bits;
            insts.set(dest, .{
                .op = if (width == 8) .store64 else .store32,
                .ty = .void,
                .lhs = first.lhs,
                .rhs = value,
                .aux = first.aux,
            });
            try self.record(dest, width);
        }
        for (ids[width..]) |id| try self.record(id, 1);
        self.count = 0;
    }
};

pub const EscapeScan = struct {
    f: *Function,
    slots: l1.DenseBitset,
    ops: []const ssa.Op,
    base: []const ValueId,
    ignore_ret: bool = false,

    pub fn direct(f: *Function, slots: l1.DenseBitset) void {
        directWith(f, slots, false);
    }

    pub fn directExceptRet(f: *Function, slots: l1.DenseBitset) void {
        directWith(f, slots, true);
    }

    fn directWith(f: *Function, slots: l1.DenseBitset, ignore_ret: bool) void {
        const ops = f.insts.items(.op);
        for (ops, 0..) |op, i| if (op == .stack_alloc) {
            slots.set(i);
        };
        const proof = EscapeScan{ .slots = slots, .ops = ops, .base = f.insts.items(.lhs), .f = f, .ignore_ret = ignore_ret };
        proof.scan();
    }

    // A dead address doesn't escape. Any surviving use of a derived
    // address (even another GEP) disqualifies its immediate stack base.
    inline fn indirect(self: @This(), v: ValueId) void {
        if (self.ops[v] == .gep) self.slots.clear(self.base[v]);
    }

    inline fn use(self: @This(), v: ValueId) void {
        self.slots.clear(v);
        self.indirect(v);
    }

    fn scan(self: @This()) void {
        for (self.ops, self.base, self.f.insts.items(.rhs), self.f.insts.items(.aux)) |op, a, b, c| {
            switch (op) {
                .param, .argument_area, .stack_alloc, .block, .atomic_fence, .nop, .trap, .jump, .unwind, .caught, .const_u64, .str_ptr, .fn_ptr, .global_addr, .extern_addr, .thread_addr => {},

                .load8, .load16, .load32, .load64 => self.indirect(a),
                .store8, .store16, .store32, .store64, .gep => {
                    self.indirect(a);
                    self.use(b);
                },
                .phi => {
                    for (self.f.phi_incomings.items[a .. a + b]) |inc| self.use(inc.value);
                },
                .call, .call_indirect, .syscall, .vector => {
                    if (op == .call_indirect) self.use(c);
                    for (self.f.call_args.items[a .. a + b]) |arg| self.use(arg);
                },
                .atomic_cas, .memchr, .select => {
                    self.use(a);
                    self.use(b);
                    self.use(c);
                },
                .ret => {
                    if (!self.ignore_ret and a != NONE) self.use(a);
                },
                .reinterpret, .float_resize, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64, .branch, .copy, .atomic_load, .sfi_load8, .sfi_load64 => {
                    if (a != NONE) self.use(a);
                },
                .v128, .add, .sub, .mul, .umulh, .smulh, .adds_c, .subs_b, .udiv, .sdiv, .urem, .bit_and, .bit_or, .bit_xor, .shl, .lsr, .asr, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fadd, .fsub, .fmul, .fdiv, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le, .atomic_store, .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor, .sfi_store8, .sfi_store64 => {
                    self.use(a);
                    self.use(b);
                },
            }
        }
    }
};
