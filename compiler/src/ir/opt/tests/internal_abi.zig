const std = @import("std");
const ssa = @import("../../ssa/mod.zig");
const opt = @import("../../opt.zig");
const internal_abi = @import("../internal_abi.zig");
const Module = ssa.Module;
const Op = ssa.Op;
const IrType = ssa.IrType;
const NONE = ssa.NONE;
const mem = std.mem;
const testing = std.testing;

fn runPass(a: mem.Allocator, m: *Module) !internal_abi.Stats {
    const dirty = try a.alloc(bool, m.functions.items.len);
    defer a.free(dirty);
    @memset(dirty, false);
    return internal_abi.run(a, a, m, dirty);
}

fn evalWord(a: mem.Allocator, m: *const Module, fn_id: ssa.FnId, args: []const ssa.Interp.Value) !u64 {
    var interp = ssa.Interp.init(a, m, .{});
    const res = try interp.call(fn_id, args);
    return res.bits();
}

test "internal_abi eliminates dead params, reindexes Borrow metadata, and clears invalidated counted slices" {
    const a = testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);

    // Callee(dead0: u64, slice_ptr: ptr [counted], dead_len: u64, kept_excl: ptr [exclusive]):
    // Only reads slice_ptr[0] and kept_excl[0]. Drops dead0 and dead_len, shifts slice_ptr -> 0, kept_excl -> 1.
    var cb = try ssa.SsaBuilder.init(a, "callee", &.{ .u64, .ptr, .u64, .ptr }, .u64);
    defer cb.deinit();
    cb.switchToBlock(try cb.createBlock());
    _ = try cb.param(0);
    const sp = try cb.param(1);
    cb.insts.items(.rhs)[sp] = @bitCast(ssa.Borrow{ .input = 1, .alignment = 1, .bytes = 1, .counted = true });
    _ = try cb.param(2);
    const kp = try cb.param(3);
    cb.insts.items(.rhs)[kp] = @bitCast(ssa.Borrow{ .input = 3, .exclusive = true, .alignment = 8, .bytes = 8 });
    // Store through kp and pass sp to a syscall/escape? Use store through kp + load from sp to avoid arg promotion.
    try cb.store64(kp, try cb.load8(sp, 0), 0);
    const res = try cb.add(try cb.reinterpret(sp, .u64), try cb.load64(kp, 0));
    try cb.ret(res);
    var cf = try cb.finish();
    cf.param_noalias_mask = 1 << 3;
    const callee_id = try m.addFunction(a, cf);

    var eb = try ssa.SsaBuilder.init(a, "entry", &.{.u64}, .u64);
    defer eb.deinit();
    eb.switchToBlock(try eb.createBlock());
    const x = try eb.param(0);
    const s1 = try eb.stackAlloc(8, 8);
    const s2 = try eb.stackAlloc(8, 8);
    try eb.store8(s1, x, 0);
    try eb.store64(s2, try eb.constU64(0), 0);
    const out = try eb.call(callee_id, .u64, &.{ x, s1, try eb.constU64(8), s2 });
    try eb.ret(try eb.add(out, try eb.load64(s2, 0)));
    const entry_id = try m.addFunction(a, try eb.finish());

    const entries = [_]ssa.FnId{entry_id};
    m.entries = &entries;

    const stats = try runPass(a, &m);
    try ssa.validateModule(a, &m);
    try testing.expectEqual(@as(u32, 2), stats.dead_params);

    const callee = &m.functions.items[callee_id];
    try testing.expectEqual(@as(u8, 2), callee.param_count);
    // Bit 3 (kept_excl) shifted to bit 1.
    try testing.expectEqual(@as(u32, 1 << 1), callee.param_noalias_mask);

    // Verify Borrow.input reindexed and counted cleared since dead_len (old param 2) was removed.
    var saw_p0 = false;
    var saw_p1 = false;
    for (0..callee.insts.len) |i| {
        const inst = callee.insts.get(i);
        if (inst.op != .param) continue;
        const b = ssa.Borrow.decode(inst) orelse return error.MissingBorrow;
        if (inst.aux == 0) {
            saw_p0 = true;
            try testing.expectEqual(@as(u5, 0), b.input);
            try testing.expect(!b.counted);
            try testing.expectEqual(@as(u8, 0), b.bytes);
        } else if (inst.aux == 1) {
            saw_p1 = true;
            try testing.expectEqual(@as(u5, 1), b.input);
            try testing.expect(b.exclusive);
        }
    }
    try testing.expect(saw_p0 and saw_p1);
}

test "internal_abi propagates identical constants across self-recursion and multi-hop chains" {
    const a = testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);

    // leaf(n, step): recursive countdown adding `step` each turn, passing `step` to self.
    var lb = try ssa.SsaBuilder.init(a, "leaf", &.{ .u64, .u64 }, .u64);
    defer lb.deinit();
    const l_entry = try lb.createBlock();
    const l_done = try lb.createBlock();
    const l_rec = try lb.createBlock();
    lb.switchToBlock(l_entry);
    const n = try lb.param(0);
    const step = try lb.param(1);
    try lb.branch(try lb.cmp(.cmp_eq, n, try lb.constU64(0)), l_done, l_rec);
    lb.switchToBlock(l_done);
    try lb.ret(try lb.constU64(0));
    lb.switchToBlock(l_rec);
    const sub = try lb.call(0, .u64, &.{ try lb.sub(n, try lb.constU64(1)), step });
    try lb.ret(try lb.add(sub, step));
    const leaf_id = try m.addFunction(a, try lb.finish());

    // mid(n, step): forwards both to leaf.
    var mb = try ssa.SsaBuilder.init(a, "mid", &.{ .u64, .u64 }, .u64);
    defer mb.deinit();
    mb.switchToBlock(try mb.createBlock());
    try mb.ret(try mb.call(leaf_id, .u64, &.{ try mb.param(0), try mb.param(1) }));
    const mid_id = try m.addFunction(a, try mb.finish());

    // entry(n): calls mid(n, 7).
    var eb = try ssa.SsaBuilder.init(a, "entry", &.{.u64}, .u64);
    defer eb.deinit();
    eb.switchToBlock(try eb.createBlock());
    try eb.ret(try eb.call(mid_id, .u64, &.{ try eb.param(0), try eb.constU64(7) }));
    const entry_id = try m.addFunction(a, try eb.finish());

    const entries = [_]ssa.FnId{entry_id};
    m.entries = &entries;

    const before = try evalWord(a, &m, entry_id, &.{.{ .word = 5 }});
    try testing.expectEqual(@as(u64, 35), before);

    const stats = try runPass(a, &m);
    try ssa.validateModule(a, &m);
    // Round 1 folds `step = 7` into `mid`; Round 2 cascades `step = 7` into recursive `leaf`!
    try testing.expectEqual(@as(u32, 2), stats.const_params);
    try testing.expectEqual(@as(u8, 1), m.functions.items[mid_id].param_count);
    try testing.expectEqual(@as(u8, 1), m.functions.items[leaf_id].param_count);

    const after = try evalWord(a, &m, entry_id, &.{.{ .word = 5 }});
    try testing.expectEqual(before, after);
}

test "internal_abi promotes read-only by-ref aggregates and unlocks caller SROA" {
    const a = testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);

    // Callee marked `inlining = .never` taking a 16-byte struct pointer and reading both 64-bit fields.
    var cb = try ssa.SsaBuilder.init(a, "sum_pair", &.{.ptr}, .u64);
    defer cb.deinit();
    cb.switchToBlock(try cb.createBlock());
    const p = try cb.param(0);
    const f0 = try cb.load64(p, 0);
    const f1 = try cb.load64(try cb.add(p, try cb.constU64(8)), 0);
    try cb.ret(try cb.add(try cb.mul(f0, try cb.constU64(3)), f1));
    var cf = try cb.finish();
    cf.attrs.inlining = .never;
    const callee_id = try m.addFunction(a, cf);

    // Caller allocates 16-byte stack_alloc, stores (x, y), passes &local to sum_pair.
    var eb = try ssa.SsaBuilder.init(a, "entry", &.{ .u64, .u64 }, .u64);
    defer eb.deinit();
    eb.switchToBlock(try eb.createBlock());
    const x = try eb.param(0);
    const y = try eb.param(1);
    const slot = try eb.stackAlloc(16, 8);
    try eb.store64(slot, x, 0);
    try eb.store64(slot, y, 8);
    try eb.ret(try eb.call(callee_id, .u64, &.{slot}));
    const entry_id = try m.addFunction(a, try eb.finish());

    const entries = [_]ssa.FnId{entry_id};
    m.entries = &entries;

    const before = try evalWord(a, &m, entry_id, &.{ .{ .word = 11 }, .{ .word = 9 } });
    try testing.expectEqual(@as(u64, 42), before);

    // Full optimizeModule runs internal_abi AND follow-up SROA on the caller.
    _ = try opt.optimizeModule(a, &m);
    try ssa.validateModule(a, &m);

    const callee = &m.functions.items[callee_id];
    const caller = &m.functions.items[entry_id];
    try testing.expectEqual(@as(u8, 2), callee.param_count);
    try testing.expectEqual(null, mem.findScalar(Op, callee.insts.items(.op), .load64));
    // Caller's stack_alloc and stores were completely dissolved into direct register args!
    try testing.expectEqual(null, mem.findScalar(Op, caller.insts.items(.op), .stack_alloc));
    try testing.expectEqual(null, mem.findScalar(Op, caller.insts.items(.op), .store64));

    const after = try evalWord(a, &m, entry_id, &.{ .{ .word = 11 }, .{ .word = 9 } });
    try testing.expectEqual(before, after);
}

test "internal_abi promotes sparse 24-byte sret and late-write out-params into u64 and pair64 returns" {
    const a = testing.allocator;
    // Case 0: hidden sret (`Borrow.made`) writing sparse offsets 0 and 16 -> `.pair64`
    // Case 1: non-zero `&mut Out` param at index 1 with earlier trap/bounds-check -> `.u64`
    for ([_]u8{ 0, 1 }) |mode| {
        var m: Module = .{};
        defer m.deinit(a);

        var cb = try ssa.SsaBuilder.init(
            a,
            "make_out",
            if (mode == 0) &.{ .ptr, .u64 } else &.{ .u64, .ptr },
            .void,
        );
        defer cb.deinit();
        if (mode == 0) {
            cb.switchToBlock(try cb.createBlock());
            const sret = try cb.param(0);
            cb.insts.items(.rhs)[sret] = @bitCast(ssa.Borrow{
                .input = 0,
                .exclusive = true,
                .made = true,
                .alignment = 8,
                .bytes = 24,
            });
            const v = try cb.param(1);
            try cb.store64(sret, try cb.add(v, try cb.constU64(1)), 0);
            try cb.store64(sret, try cb.mul(v, try cb.constU64(5)), 16);
            try cb.ret(null);
        } else {
            const b_entry = try cb.createBlock();
            const b_ok = try cb.createBlock();
            const b_bad = try cb.createBlock();
            cb.switchToBlock(b_entry);
            const v = try cb.param(0);
            const out = try cb.param(1);
            try cb.branch(try cb.cmp(.cmp_ult, v, try cb.constU64(100)), b_ok, b_bad);
            cb.switchToBlock(b_bad);
            try cb.trap();
            cb.switchToBlock(b_ok);
            try cb.store32(out, try cb.add(v, try cb.constU64(7)), 4);
            try cb.ret(null);
        }
        var cf = try cb.finish();
        cf.attrs.inlining = .never;
        cf.param_noalias_mask = if (mode == 0) 1 else (1 << 1);
        const callee_id = try m.addFunction(a, cf);

        var eb = try ssa.SsaBuilder.init(a, "entry", &.{.u64}, .u64);
        defer eb.deinit();
        eb.switchToBlock(try eb.createBlock());
        const x = try eb.param(0);
        const dst = try eb.stackAlloc(24, 8);
        try eb.store64(dst, try eb.constU64(0xaaaa), 8);
        if (mode == 0) {
            _ = try eb.call(callee_id, .void, &.{ dst, x });
            const sum = try eb.add(try eb.load64(dst, 0), try eb.load64(dst, 16));
            try eb.ret(try eb.add(sum, try eb.load64(dst, 8)));
        } else {
            _ = try eb.call(callee_id, .void, &.{ x, dst });
            try eb.ret(try eb.add(try eb.load32(dst, 4), try eb.load64(dst, 8)));
        }
        const entry_id = try m.addFunction(a, try eb.finish());

        const entries = [_]ssa.FnId{entry_id};
        m.entries = &entries;

        const before = try evalWord(a, &m, entry_id, &.{.{ .word = 10 }});
        const stats = try runPass(a, &m);
        try ssa.validateModule(a, &m);

        const callee = &m.functions.items[callee_id];
        try testing.expectEqual(@as(u8, 1), callee.param_count);
        if (mode == 0) {
            try testing.expectEqual(@as(u32, 1), stats.sret_to_pair);
            try testing.expectEqual(IrType.pair64, callee.ret_type);
        } else {
            try testing.expectEqual(@as(u32, 1), stats.sret_to_scalar);
            try testing.expectEqual(IrType.u64, callee.ret_type);
        }

        const after = try evalWord(a, &m, entry_id, &.{.{ .word = 10 }});
        try testing.expectEqual(before, after);
    }
}

test "internal_abi drops unused scalar return values" {
    const a = testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);

    var cb = try ssa.SsaBuilder.init(a, "side_effect", &.{.ptr}, .u64);
    defer cb.deinit();
    cb.switchToBlock(try cb.createBlock());
    const p = try cb.param(0);
    try cb.store64(p, try cb.constU64(99), 0);
    try cb.ret(try cb.constU64(1234));
    const callee_id = try m.addFunction(a, try cb.finish());

    var eb = try ssa.SsaBuilder.init(a, "entry", &.{.ptr}, .void);
    defer eb.deinit();
    eb.switchToBlock(try eb.createBlock());
    _ = try eb.call(callee_id, .u64, &.{try eb.param(0)});
    try eb.ret(null);
    const entry_id = try m.addFunction(a, try eb.finish());

    const entries = [_]ssa.FnId{entry_id};
    m.entries = &entries;

    const stats = try runPass(a, &m);
    try ssa.validateModule(a, &m);
    try testing.expectEqual(@as(u32, 1), stats.dropped_returns);
    try testing.expectEqual(IrType.void, m.functions.items[callee_id].ret_type);
}

test "internal_abi preserves soundness across negative controls" {
    const a = testing.allocator;
    const Case = enum {
        no_entries,
        exported,
        fn_ptr,
        vtable,
        data_ptr,
        escaping_ptr,
        aliasing_call,
        possibly_null,
        tail_called,
        max_params_cap,
        wrapped_offset,
    };

    for (std.enums.values(Case)) |case| {
        var m: Module = .{};
        defer m.deinit(a);

        // Build a callee that would otherwise be eligible for dead-param / arg-promotion.
        const callee_id: ssa.FnId = switch (case) {
            .max_params_cap => blk: {
                // 6 params already: promoting a 2-field struct would exceed max_register_params (6).
                var cb = try ssa.SsaBuilder.init(a, "wide", &.{ .ptr, .u64, .u64, .u64, .u64, .u64 }, .u64);
                defer cb.deinit();
                cb.switchToBlock(try cb.createBlock());
                const p = try cb.param(0);
                var sum = try cb.add(try cb.load64(p, 0), try cb.load64(p, 8));
                for (1..6) |k| sum = try cb.add(sum, try cb.param(@intCast(k)));
                try cb.ret(sum);
                break :blk try m.addFunction(a, try cb.finish());
            },
            .escaping_ptr => blk: {
                var cb = try ssa.SsaBuilder.init(a, "esc", &.{ .ptr, .ptr }, .u64);
                defer cb.deinit();
                cb.switchToBlock(try cb.createBlock());
                const p = try cb.param(0);
                const sink = try cb.param(1);
                try cb.store64(sink, p, 0);
                try cb.ret(try cb.load64(p, 0));
                break :blk try m.addFunction(a, try cb.finish());
            },
            .aliasing_call => blk: {
                // Non-readonly, non-exclusive callee writes through p1 and reads p0; caller passes (slot, slot).
                var cb = try ssa.SsaBuilder.init(a, "alias", &.{ .ptr, .ptr }, .u64);
                defer cb.deinit();
                cb.switchToBlock(try cb.createBlock());
                const p0 = try cb.param(0);
                const p1 = try cb.param(1);
                try cb.store64(p1, try cb.constU64(77), 0);
                try cb.ret(try cb.load64(p0, 0));
                break :blk try m.addFunction(a, try cb.finish());
            },
            .possibly_null => blk: {
                // Loads from p only when cond != 0; caller passes unknown raw pointer without Borrow proof.
                var cb = try ssa.SsaBuilder.init(a, "cond_load", &.{ .ptr, .u64 }, .u64);
                defer cb.deinit();
                const b0 = try cb.createBlock();
                const b1 = try cb.createBlock();
                const b2 = try cb.createBlock();
                cb.switchToBlock(b0);
                const p = try cb.param(0);
                const cond = try cb.param(1);
                try cb.branch(cond, b1, b2);
                cb.switchToBlock(b1);
                try cb.ret(try cb.load64(p, 0));
                cb.switchToBlock(b2);
                try cb.ret(try cb.constU64(0));
                break :blk try m.addFunction(a, try cb.finish());
            },
            .wrapped_offset => blk: {
                // Wrapping arithmetic `(p + (u64::MAX - 7)) + 8` wraps back to offset 0; must be rejected!
                var cb = try ssa.SsaBuilder.init(a, "wrap", &.{ .ptr, .u64 }, .u64);
                defer cb.deinit();
                cb.switchToBlock(try cb.createBlock());
                const p = try cb.param(0);
                const x = try cb.param(1);
                const far = try cb.add(p, try cb.constU64(std.math.maxInt(u64) - 7));
                const back = try cb.add(far, try cb.constU64(8));
                try cb.ret(try cb.add(try cb.load64(back, 0), x));
                break :blk try m.addFunction(a, try cb.finish());
            },
            else => blk: {
                var cb = try ssa.SsaBuilder.init(a, "pinned", &.{ .ptr, .u64 }, .u64);
                defer cb.deinit();
                cb.switchToBlock(try cb.createBlock());
                const p = try cb.param(0);
                _ = try cb.param(1); // dead param that MUST NOT be dropped when pinned!
                try cb.ret(try cb.load64(p, 0));
                break :blk try m.addFunction(a, try cb.finish());
            },
        };

        const orig_params = m.functions.items[callee_id].param_count;

        var eb = try ssa.SsaBuilder.init(a, "entry", &.{ .ptr, .u64 }, .u64);
        defer eb.deinit();
        eb.switchToBlock(try eb.createBlock());
        const ep = try eb.param(0);
        const ex = try eb.param(1);
        const slot = try eb.stackAlloc(16, 8);
        try eb.store64(slot, ex, 0);
        try eb.store64(slot, ex, 8);
        const res = switch (case) {
            .max_params_cap => try eb.call(callee_id, .u64, &.{ slot, ex, ex, ex, ex, ex }),
            .escaping_ptr => try eb.call(callee_id, .u64, &.{ slot, ep }),
            .aliasing_call => try eb.call(callee_id, .u64, &.{ slot, slot }),
            .possibly_null => try eb.call(callee_id, .u64, &.{ ep, ex }),
            .fn_ptr => blk: {
                const fp = try eb.fnPtr(callee_id);
                const c = try eb.call(callee_id, .u64, &.{ slot, ex });
                break :blk try eb.add(c, try eb.reinterpret(fp, .u64));
            },
            else => try eb.call(callee_id, .u64, &.{ slot, ex }),
        };
        if (case == .tail_called) {
            try eb.tailRet(res);
        } else {
            try eb.ret(res);
        }
        const entry_id = try m.addFunction(a, try eb.finish());

        const entries = [_]ssa.FnId{entry_id};
        const exports = [_]Module.Export{.{
            .name = "exp",
            .function = callee_id,
            .params = &.{ .ptr, .u64 },
            .result = .u64,
        }};
        if (case != .no_entries) m.entries = &entries;
        if (case == .exported) m.exports = &exports;
        if (case == .vtable) _ = try m.addVtable(a, &@as([8]u8, @splat(0)), &.{callee_id});
        if (case == .data_ptr) {
            const g_off = try m.addGlobal(a, &@as([8]u8, @splat(0)), 8);
            try m.addDataPointer(a, .{ .at = g_off, .target = .{ .function = callee_id } });
        }

        const stats = try runPass(a, &m);
        try ssa.validateModule(a, &m);
        try testing.expectEqual(@as(u32, 0), stats.functions_changed);
        try testing.expectEqual(orig_params, m.functions.items[callee_id].param_count);
    }
}

test "internal_abi handles unwinding calls soundly for arg promotion and sret" {
    const a = testing.allocator;
    // Case 0: single-pred normal block -> promotes both `in` (arg promote) and `out` (`sret_to_pair`)!
    // Case 1: shared normal block (2 preds) -> `sret` refused, arg promotion still sound!
    // Case 2: non-`made` callee can unwind AFTER writing `out` -> `sret` refused!
    for ([_]u8{ 0, 1, 2 }) |case| {
        var m: Module = .{};
        defer m.deinit(a);

        // External-like helper that may unwind (contains a trap).
        var may_fail = try ssa.SsaBuilder.init(a, "may_fail", &.{.u64}, .void);
        defer may_fail.deinit();
        const mf0 = try may_fail.createBlock();
        const mf1 = try may_fail.createBlock();
        const mf2 = try may_fail.createBlock();
        may_fail.switchToBlock(mf0);
        try may_fail.branch(try may_fail.param(0), mf1, mf2);
        may_fail.switchToBlock(mf1);
        try may_fail.trap();
        may_fail.switchToBlock(mf2);
        try may_fail.ret(null);
        const fail_id = try m.addFunction(a, try may_fail.finish());

        // Callee(out: ptr [exclusive], in: ptr [frozen]):
        var cb = try ssa.SsaBuilder.init(a, "work", &.{ .ptr, .ptr }, .void);
        defer cb.deinit();
        cb.switchToBlock(try cb.createBlock());
        const out = try cb.param(0);
        const in = try cb.param(1);
        cb.insts.items(.rhs)[in] = @bitCast(ssa.Borrow{ .input = 1, .frozen = true, .alignment = 8, .bytes = 8 });
        const v = try cb.load64(in, 0);
        if (case == 2) {
            // Writes `out` BEFORE a potentially unwinding call -> must refuse non-`made` sret promotion!
            try cb.store64(out, v, 0);
            _ = try cb.call(fail_id, .void, &.{v});
            try cb.store64(out, try cb.add(v, try cb.constU64(1)), 8);
        } else {
            _ = try cb.call(fail_id, .void, &.{v});
            try cb.store64(out, v, 0);
            try cb.store64(out, try cb.add(v, try cb.constU64(1)), 8);
        }
        try cb.ret(null);
        var cf = try cb.finish();
        cf.param_noalias_mask = 1;
        const callee_id = try m.addFunction(a, cf);

        // Caller with `unwind(normal, pad)`. In case 1, an alternate branch also jumps to `normal`.
        var eb = try ssa.SsaBuilder.init(a, "entry", &.{.u64}, .u64);
        defer eb.deinit();
        const b_entry = try eb.createBlock();
        const b_call = try eb.createBlock();
        const b_normal = try eb.createBlock();
        const b_pad = try eb.createBlock();
        eb.switchToBlock(b_entry);
        const x = try eb.param(0);
        const in_slot = try eb.stackAlloc(8, 8);
        const out_slot = try eb.stackAlloc(16, 8);
        try eb.store64(in_slot, x, 0);
        try eb.store64(out_slot, try eb.constU64(0), 0);
        try eb.store64(out_slot, try eb.constU64(0), 8);
        if (case == 1) {
            try eb.branch(x, b_call, b_normal);
        } else {
            try eb.jump(b_call);
        }
        eb.switchToBlock(b_call);
        _ = try eb.call(callee_id, .void, &.{ out_slot, in_slot });
        try eb.unwind(b_normal, b_pad);
        eb.switchToBlock(b_pad);
        _ = try eb.caught(.cleanup);
        try eb.ret(try eb.load64(out_slot, 0));
        eb.switchToBlock(b_normal);
        try eb.ret(try eb.add(try eb.load64(out_slot, 0), try eb.load64(out_slot, 8)));
        const entry_id = try m.addFunction(a, try eb.finish());

        const entries = [_]ssa.FnId{entry_id};
        m.entries = &entries;

        const stats = try runPass(a, &m);
        try ssa.validateModule(a, &m);

        const callee = &m.functions.items[callee_id];
        if (case == 0) {
            try testing.expectEqual(@as(u32, 1), stats.sret_to_pair);
            try testing.expectEqual(@as(u32, 1), stats.promoted_params);
            try testing.expectEqual(IrType.pair64, callee.ret_type);
            try testing.expectEqual(@as(u8, 1), callee.param_count);
        } else {
            try testing.expectEqual(@as(u32, 0), stats.sret_to_pair);
            try testing.expectEqual(@as(u32, 1), stats.promoted_params);
            try testing.expectEqual(IrType.void, callee.ret_type);
            try testing.expectEqual(@as(u8, 2), callee.param_count);
        }
    }
}

test "internal_abi stops cleanly at its bounded round limit on deep constant chains" {
    const a = testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);

    // 4-hop chain: entry -> f3 -> f2 -> f1 -> f0 (passing constant 9 down the chain).
    var f0 = try ssa.SsaBuilder.init(a, "f0", &.{ .u64, .u64 }, .u64);
    defer f0.deinit();
    f0.switchToBlock(try f0.createBlock());
    try f0.ret(try f0.add(try f0.param(0), try f0.param(1)));
    var prev_id = try m.addFunction(a, try f0.finish());

    for (0..3) |_| {
        var fb = try ssa.SsaBuilder.init(a, "hop", &.{ .u64, .u64 }, .u64);
        defer fb.deinit();
        fb.switchToBlock(try fb.createBlock());
        try fb.ret(try fb.call(prev_id, .u64, &.{ try fb.param(0), try fb.param(1) }));
        prev_id = try m.addFunction(a, try fb.finish());
    }

    var eb = try ssa.SsaBuilder.init(a, "entry", &.{.u64}, .u64);
    defer eb.deinit();
    eb.switchToBlock(try eb.createBlock());
    try eb.ret(try eb.call(prev_id, .u64, &.{ try eb.param(0), try eb.constU64(9) }));
    const entry_id = try m.addFunction(a, try eb.finish());

    const entries = [_]ssa.FnId{entry_id};
    m.entries = &entries;

    const stats = try runPass(a, &m);
    try ssa.validateModule(a, &m);
    // Bounded to 3 rounds: folds the first 3 hops and leaves f0 valid and untouched.
    try testing.expectEqual(@as(u32, 3), stats.const_params);
    try testing.expectEqual(@as(u8, 2), m.functions.items[0].param_count);
    try testing.expectEqual(@as(u64, 19), try evalWord(a, &m, entry_id, &.{.{ .word = 10 }}));
}

test "internal_abi pins wrappers with mandatory tail returns even when their result is unused" {
    const a = testing.allocator;
    var m: Module = .{};
    defer m.deinit(a);

    var tb = try ssa.SsaBuilder.init(a, "target", &.{.u64}, .u64);
    defer tb.deinit();
    tb.switchToBlock(try tb.createBlock());
    try tb.ret(try tb.add(try tb.param(0), try tb.constU64(1)));
    const target_id = try m.addFunction(a, try tb.finish());

    var wb = try ssa.SsaBuilder.init(a, "wrapper", &.{.u64}, .u64);
    defer wb.deinit();
    wb.switchToBlock(try wb.createBlock());
    try wb.tailRet(try wb.call(target_id, .u64, &.{try wb.param(0)}));
    const wrapper_id = try m.addFunction(a, try wb.finish());

    var eb = try ssa.SsaBuilder.init(a, "entry", &.{.u64}, .void);
    defer eb.deinit();
    eb.switchToBlock(try eb.createBlock());
    // Caller ignores wrapper's return value; wrapper's mandatory tail return must stay intact.
    _ = try eb.call(wrapper_id, .u64, &.{try eb.param(0)});
    try eb.ret(null);
    const entry_id = try m.addFunction(a, try eb.finish());

    const entries = [_]ssa.FnId{entry_id};
    m.entries = &entries;

    const stats = try runPass(a, &m);
    try ssa.validateModule(a, &m);
    try testing.expectEqual(@as(u32, 0), stats.functions_changed);
    try testing.expectEqual(IrType.u64, m.functions.items[wrapper_id].ret_type);
    try testing.expectEqual(IrType.u64, m.functions.items[target_id].ret_type);
}

test "internal_abi parallel CallIndex, memoized escape analysis, and parallel rewrites match serial output" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const build = struct {
        fn make(alloc: mem.Allocator) !struct { m: Module, entry: ssa.FnId } {
            var m: Module = .{};
            const ext_sym = try m.internExternSym(alloc, "custom_escape");
            var callees: [16]ssa.FnId = undefined;
            for (&callees, 0..) |*slot, k| {
                var cb = try ssa.SsaBuilder.init(alloc, "callee", &.{ .ptr, .u64 }, .u64);
                defer cb.deinit();
                cb.switchToBlock(try cb.createBlock());
                const ptr = try cb.param(0);
                const c = try cb.param(1);
                const v0 = try cb.load64(ptr, 0);
                const v1 = try cb.load64(ptr, 8);
                try cb.ret(try cb.add(try cb.add(v0, v1), try cb.add(c, try cb.constU64(k + 1))));
                var cf = try cb.finish();
                cf.attrs.inlining = .never;
                slot.* = try m.addFunction(alloc, cf);
            }
            var callers: [16]ssa.FnId = undefined;
            for (&callers, 0..) |*slot, k| {
                var kb = try ssa.SsaBuilder.init(alloc, "caller", &.{.u64}, .u64);
                defer kb.deinit();
                kb.switchToBlock(try kb.createBlock());
                const x = try kb.param(0);
                const buf = try kb.stackAlloc(16, 8);
                try kb.store64(buf, x, 0);
                try kb.store64(buf, try kb.add(x, try kb.constU64(k + 2)), 8);
                // Half the callers escape `buf` via an unknown extern call; half keep it private.
                if ((k & 1) == 1) {
                    const ext = try kb.externAddr(ext_sym);
                    _ = try kb.callIndirect(ext, .void, &.{buf});
                }
                const r = try kb.call(callees[k], .u64, &.{ buf, try kb.constU64(7) });
                try kb.ret(r);
                var kf = try kb.finish();
                kf.attrs.inlining = .never;
                slot.* = try m.addFunction(alloc, kf);
            }
            var eb = try ssa.SsaBuilder.init(alloc, "entry", &.{.u64}, .u64);
            defer eb.deinit();
            eb.switchToBlock(try eb.createBlock());
            const p = try eb.param(0);
            var sum = try eb.constU64(0);
            for (callers) |cid| sum = try eb.add(sum, try eb.call(cid, .u64, &.{p}));
            try eb.ret(sum);
            const entry = try m.addFunction(alloc, try eb.finish());
            m.entries = try alloc.dupe(ssa.FnId, &.{entry});
            return .{ .m = m, .entry = entry };
        }
    }.make;

    var serial = try build(a);
    var parallel = try build(a);
    const serial_dirty = try a.alloc(bool, serial.m.functions.items.len);
    @memset(serial_dirty, false);
    const parallel_dirty = try a.alloc(bool, parallel.m.functions.items.len);
    @memset(parallel_dirty, false);

    const lease = try ssa.jobs.lease(parallel.m.functions.items.len, 4);
    defer if (lease) |owned| owned.release();
    const team = if (lease) |owned| owned.pool else null;

    const s_stats = try internal_abi.runWith(a, a, &serial.m, serial_dirty, null, null, null);
    const p_stats = try internal_abi.runWith(a, a, &parallel.m, parallel_dirty, null, null, team);
    try ssa.validateModule(a, &serial.m);
    try ssa.validateModule(a, &parallel.m);
    try testing.expectEqual(s_stats, p_stats);
    try testing.expect(p_stats.const_params >= 16);
    try testing.expect(p_stats.promoted_params >= 8);
    try testing.expectEqualSlices(bool, serial_dirty, parallel_dirty);
    for (serial.m.functions.items, parallel.m.functions.items) |*sf, *pf| {
        try testing.expectEqual(ssa.digest.of(sf), ssa.digest.of(pf));
    }
}
