const std = @import("std");
const e = @import("egraph_superopt.zig");
const c = @import("val_superopt_cache.zig");
const a = std.testing.allocator;
const expect = std.testing.expect;
const eq = std.testing.expectEqual;
const D = e.ExprDag;
const O = e.Op;
const all = std.math.maxInt(u64);
const now = @import("platform.zig").now;

fn diff(d: *D, code: []const u8, n: usize) !void {
    const b = try e.emitArm64(a, d);
    defer a.free(b);
    const slow = try e.JitFn.load(b);
    defer slow.deinit();
    const fast = try e.JitFn.load(code);
    defer fast.deinit();
    const edges = [_]u64{ 0, 1, all, 1 << 63, (1 << 63) - 1 };
    var s: u64 = 0xdeadbeef;
    for (0..n + 25) |i| {
        var v: [4]u64 = undefined;
        for (&v, 0..) |*x, j| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            x.* = if (i < 25) edges[if (j % 2 == 0) i % 5 else i / 5] else s;
        }
        const ref = e.evalReference(d, v);
        try eq(ref, slow.call(v[0], v[1], v[2], v[3]));
        try eq(ref, fast.call(v[0], v[1], v[2], v[3]));
    }
}
fn has(b: []const u8, m: u32, w: u32) !void {
    var i: usize = 0;
    while (i + 4 <= b.len) : (i += 4) if (std.mem.readInt(u32, b[i..][0..4], .little) & m == w) return;
    return error.MissingInstruction;
}
fn check(d: *D, root: u32, want: O) !void {
    d.root = root;
    var r = try e.superoptimize(a, d, .{});
    defer r.deinit();
    const op = r.best.nodes.items[r.best.root].op;
    errdefer std.debug.print("expected {s}, got {s}, cycles {d} -> {d}\n", .{ @tagName(want), @tagName(op), r.pre_cycles, r.post_cycles });
    if (want == .rotl or want == .ror) try expect(op == .rotl or op == .ror) else try eq(want, op);
    try expect(r.pre_cycles > r.post_cycles);
    try eq(r.pre_cycles - r.post_cycles, r.cycle_savings);
    try expect(r.trace.len > 0);
    try eq(d.valId(), r.pre_ir_hash);
    try eq(r.best.valId(), r.post_ir_hash);
    const b = r.arm64_bytes;
    try eq(e.witnessDigest(r.pre_ir_hash, r.post_ir_hash, r.trace, b), r.witness_digest);
    try expect(!std.mem.eql(u8, &e.witnessDigest(r.post_ir_hash, r.pre_ir_hash, r.trace, b), &r.witness_digest));
    if (want == .madd) try has(b, 0xffe08000, 0x9b000000);
    if (want == .msub) try has(b, 0xffe08000, 0x9b008000);
    if (want == .rotl or want == .ror) try has(b, 0xffe0fc00, 0x93c00000 | (51 << 10));
    if (want == .add_lsl or want == .sub_lsl) try has(b, 0xffe00000, if (want == .add_lsl) 0x8b000000 else 0xcb000000);
    try diff(d, b, 128);
}
test "carry decompositions, partitions, rotate both orders" {
    var d = D.init(a);
    defer d.deinit();
    const x = try d.param(0);
    const y = try d.param(1);
    const both = try d.add(.and_, x, y, 0);
    const carry = try d.add(.shl, both, try d.konst(1), 0);
    const parity = try d.add(.xor, x, y, 0);
    const either = try d.add(.or_, x, y, 0);
    const l = try d.add(.shl, x, try d.konst(13), 0);
    const r = try d.add(.lsr, x, try d.konst(51), 0);
    try check(&d, try d.add(.or_, l, r, 0), .rotl);
    try check(&d, try d.add(.or_, r, l, 0), .ror);
    try check(&d, try d.add(.add, parity, carry, 0), .add);
    try check(&d, try d.add(.add, carry, parity, 0), .add);
    try check(&d, try d.add(.add, either, both, 0), .add);
    try check(&d, try d.add(.add, both, either, 0), .add);
    try check(&d, try d.add(.or_, both, try d.add(.and_, x, try d.add(.not, y, 0, 0), 0), 0), .param);
    const lo = try d.add(.and_, x, try d.konst(255), 0);
    const hi = try d.add(.and_, x, try d.konst(all - 255), 0);
    try check(&d, try d.add(.or_, lo, hi, 0), .param);
    try check(&d, try d.add(.and_, lo, try d.konst(0x1f0), 0), .and_);
}
test "strength reduction, fused arithmetic and inverted operands" {
    var d = D.init(a);
    defer d.deinit();
    const x = try d.param(0);
    const y = try d.param(1);
    const z = try d.param(2);
    for ([_]u64{ 2, 64, 1 << 63, 3, 5, 9, 17 }) |k| try check(&d, try d.add(.mul, x, try d.konst(k), 0), if (@popCount(k) == 1) .shl else .add_lsl);
    const p = try d.add(.mul, x, y, 0);
    const s = try d.add(.shl, x, try d.konst(6), 0);
    try check(&d, try d.add(.add, p, z, 0), .madd);
    try check(&d, try d.add(.add, z, p, 0), .madd);
    try check(&d, try d.add(.sub, z, p, 0), .msub);
    try check(&d, try d.add(.add, z, s, 0), .add_lsl);
    try check(&d, try d.add(.add, s, z, 0), .add_lsl);
    try check(&d, try d.add(.sub, z, s, 0), .sub_lsl);
    const inv = try d.add(.not, y, 0, 0);
    for ([_]O{ .and_, .or_, .xor }, [_]O{ .bic, .orn, .eon }) |op, want| {
        try check(&d, try d.add(op, x, inv, 0), want);
        try check(&d, try d.add(op, inv, x, 0), want);
    }
}
test "signed selects, involutions, identities, annihilators and constants" {
    var d = D.init(a);
    defer d.deinit();
    const x = try d.param(0);
    const y = try d.param(1);
    const z = try d.konst(0);
    const m = try d.konst(all);
    const neg = try d.add(.neg, x, 0, 0);
    for ([_]O{ .neg, .not }) |op| try check(&d, try d.add(op, try d.add(op, x, 0, 0), 0, 0), .param);
    try check(&d, try d.add(.select, try d.add(.lt_s, x, z, 0), neg, x), .abs);
    try check(&d, try d.add(.select, try d.add(.gt_s, z, x, 0), neg, x), .abs);
    for ([_]O{ .lt_s, .gt_s }) |op| {
        try check(&d, try d.add(.select, try d.add(op, x, y, 0), x, y), if (op == .lt_s) .min_s else .max_s);
        try check(&d, try d.add(.select, try d.add(op, y, x, 0), x, y), if (op == .lt_s) .max_s else .min_s);
    }
    for ([_]O{ .add, .sub, .or_, .xor, .shl, .lsr }) |op| try check(&d, try d.add(op, x, z, 0), .param);
    try check(&d, try d.add(.mul, x, try d.konst(1), 0), .param);
    try check(&d, try d.add(.and_, x, m, 0), .param);
    for ([_]O{ .and_, .or_ }) |op| try check(&d, try d.add(op, x, x, 0), .param);
    for ([_]O{ .sub, .xor }) |op| try check(&d, try d.add(op, x, x, 0), .konst);
    for ([_]O{ .mul, .and_ }) |op| try check(&d, try d.add(op, x, z, 0), .konst);
    try check(&d, try d.add(.or_, x, m, 0), .konst);
    const p = try d.add(.add, try d.konst(7), x, 0);
    try check(&d, try d.add(.add, p, try d.konst(11), 0), .add);
    try check(&d, try d.add(.add, p, try d.konst(all - 6), 0), .param);
}
fn body(d: *D) !void {
    const x = try d.param(0);
    const y = try d.param(1);
    const z = try d.param(2);
    const prod = try d.add(.mul, x, y, 0);
    const p = try d.add(.add, prod, z, 0);
    const l = try d.add(.shl, p, try d.konst(13), 0);
    const r = try d.add(.lsr, p, try d.konst(51), 0);
    const rot = try d.add(.or_, l, r, 0);
    const q = try d.add(.mul, rot, try d.konst(9), 0);
    const bit = try d.add(.and_, q, y, 0);
    _ = try d.add(.add, try d.add(.or_, q, y, 0), bit, 0);
}
test "compound saturation and live dependency chain" {
    var d = D.init(a);
    defer d.deinit();
    try body(&d);
    const t = now();
    var r = try e.superoptimize(a, &d, .{});
    defer r.deinit();
    std.debug.print("cold saturation, extraction and codegen {d} us\n", .{(now() - t) / 1000});
    try expect(r.trace.len >= 4 and r.cycle_savings > 0);
    try has(r.arm64_bytes, 0xffe08000, 0x9b000000);
    try has(r.arm64_bytes, 0xffe0fc00, 0x93c00000 | (51 << 10));
    try has(r.arm64_bytes, 0xffe0fc00, 0x8b000000 | (3 << 10));
    try diff(&d, r.arm64_bytes, 10000);
    const b = try e.emitArm64Loop(a, &d);
    defer a.free(b);
    const f = try e.emitArm64Loop(a, &r.best);
    defer a.free(f);
    const slow = try e.JitFn.load(b);
    defer slow.deinit();
    const fast = try e.JitFn.load(f);
    defer fast.deinit();
    try eq(77, fast.call(77, 5, 13, 0));
    const start = now();
    const ref = slow.call(77, 5, 13, 10_000_000);
    const mid = now();
    const sum = fast.call(77, 5, 13, 10_000_000);
    const stop = now();
    try eq(ref, sum);
    const ratio = @as(f64, @floatFromInt(mid - start)) / @as(f64, @floatFromInt(stop - mid));
    std.debug.print("10M iterations {d} vs {d} ns, {d:.2}x checksum {x}\n", .{ mid - start, stop - mid, ratio, sum });
}
test "budget exhaustion and four-input variable shifts" {
    var d = D.init(a);
    defer d.deinit();
    try body(&d);
    try std.testing.expectError(error.NodeLimit, e.superoptimize(a, &d, .{ .max_nodes = 3 }));
    const k = try d.param(3);
    var p = k;
    for ([_]O{ .lsr, .shl, .asr, .rotl, .ror, .eq }) |op| {
        p = try d.add(op, p, k, 0);
        var r = try e.superoptimize(a, &d, .{ .max_iters = 2, .max_matches_per_iter = 3 });
        defer r.deinit();
        try diff(&d, r.arm64_bytes, 256);
    }
}
fn flip(fd: c_int, offset: usize) !void {
    var b: [1]u8 = undefined;
    try eq(1, @import("../store/os_fast.zig").pread(fd, &b, 1, @intCast(offset)));
    b[0] ^= 1;
    try eq(1, @import("../store/os_fast.zig").pwrite(fd, &b, 1, @intCast(offset)));
}
test "ValId warm lookup, persistence and one-bit corruption" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    var d = D.init(a);
    defer d.deinit();
    try body(&d);
    const id = d.valId();
    var buf: [128]u8 = undefined;
    const path = try std.fmt.bufPrintSentinel(&buf, "/tmp/bvso-{x}", .{now()}, 0);
    defer _ = std.c.unlink(path.ptr);
    var witness: e.ValId = undefined;
    var size: usize = undefined;
    {
        var db = try c.Cache.open(a, path.ptr);
        defer db.deinit();
        try expect(db.lookup(id) == null);
        var cold = try c.superoptCached(&db, a, &d, .{});
        defer cold.deinit();
        try expect(!cold.cache_hit and cold.entry.verified_flag);
        witness = cold.entry.witness_digest;
        size = cold.entry.arm64_bytes.len;
    }
    {
        var db = try c.Cache.open(a, path.ptr);
        defer db.deinit();
        var warm = try c.superoptCached(&db, a, &d, .{});
        defer warm.deinit();
        try expect(warm.cache_hit);
        try eq(witness, (try db.lookupVerified(id)).?.witness_digest);
        const start = now();
        for (0..10000) |_| {
            std.mem.doNotOptimizeAway(&db);
            const hit = db.lookup(id) orelse return error.LostEntry;
            std.mem.doNotOptimizeAway(hit.arm64_bytes.ptr);
        }
        const ns = (now() - start) / 10000;
        std.debug.print("warm ValId lookup {d} ns, cached call {d} ns\n", .{ ns, warm.elapsed_ns });
        if (@import("builtin").mode == .fast) try expect(ns < 1000);
    }
    const fd = std.c.open(path.ptr, .{ .ACCMODE = .RDWR });
    try expect(fd >= 0);
    defer _ = std.c.close(fd);
    const code = c.header_len + c.record_prefix_len;
    for ([_]usize{ 0, c.header_len + 8, code, code + size + 31 }) |offset| {
        try flip(fd, offset);
        try std.testing.expectError(if (offset == 0) error.CorruptCacheHeader else error.CorruptCacheRecord, c.Cache.open(a, path.ptr));
        try flip(fd, offset);
    }
}
test "reachable digest ignores dead nodes and sharing, spill pressure preserves live values" {
    var d = D.init(a);
    defer d.deinit();
    const x = try d.param(0);
    _ = try d.add(.add, x, x, 0);
    const id = d.valId();
    _ = try d.konst(1234);
    _ = try d.add(.add, try d.param(0), x, 0);
    try eq(id, d.valId());
    const y = try d.param(1);
    var live: [30]u32 = undefined;
    for (&live, 1..) |*node, i| node.* = try d.add(.xor, x, try d.konst(i), 0);
    var p = y;
    for (live) |node| p = try d.add(.sub, node, p, 0);
    var r = try e.superoptimize(a, &d, .{ .max_iters = 2 });
    defer r.deinit();
    try diff(&d, r.arm64_bytes, 512);
}
test "deep shared recurrence has finite extraction cost" {
    var d = D.init(a);
    defer d.deinit();
    var x = try d.param(0);
    var y = try d.param(1);
    for (0..128) |_| {
        const z = try d.add(.sub, x, y, 0);
        x = y;
        y = z;
    }
    var r = try e.superoptimize(a, &d, .{});
    defer r.deinit();
    try diff(&d, r.arm64_bytes, 256);
}
