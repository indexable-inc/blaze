//! Pairs of programs whose one difference is known, as clang -O2 wrote them for the C in each comment. A model of a
//! core and a matcher can both be wrong without failing, so each pair must give this one finding, and a pair without a
//! difference must give none.
const std = @import("std");
const findings = @import("asm_findings.zig");
const flow = @import("asm_flow.zig");
const weighing = @import("asm_weight.zig");
const Waste = @import("asm_facts.zig").Waste;
const S = []const u8;
const Allocator = std.mem.Allocator;
const mem = std.mem;
const testing = std.testing;

/// The loops of two texts, without a run.
fn compare(a: Allocator, one: S, other: S) !findings.Report {
    var inputs: [2]findings.Input = undefined;
    for (&inputs, [2]S{ one, other }) |*input, text| {
        const p = try a.create(flow.Program);
        p.* = try flow.fromText(a, text);
        input.* = .{ .side = try .init(a, p), .weights = undefined, .cycles = null, .instructions = null };
        input.weights = try weighing.guessed(a, input.side);
    }
    return findings.analyse(a, inputs, .{});
}

/// A's worst finding must be large and have this cause first, and the other way round it must be no loss.
fn expectCause(one: S, other: S, words: S, low: f64, high: f64) !void {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const worst = (try compare(a, one, other)).findings[0];
    errdefer std.debug.print("{d:.1} : {d:.1}, {any}\n", .{ worst.a, worst.b, worst.causes });
    try testing.expect(worst.gap() > 0.1 * worst.a);
    try testing.expect(!worst.same_code);
    try testing.expect(worst.causes.len > 0);
    const cause = worst.causes[0];
    errdefer std.debug.print("{s}\n", .{cause.text});
    try testing.expect(mem.find(u8, cause.text, words) != null);
    try testing.expect(cause.proof.len > 0);
    try testing.expectApproxEqAbs(low, cause.low, 0.03);
    try testing.expectApproxEqAbs(high, cause.high, 0.03);
    const back = try compare(a, other, one);
    for (back.findings) |finding| try testing.expect(finding.gap() <= 0.1 * back.cycles[0]);
}

test "a loop without vectors" {
    // One item a cycle against eight in two.
    try expectCause(scalar_sum, vector_sum, "vectors and A on one item. Nothing in the loop forbids it", 0.75, 0.75);
}

test "a check in the loop is why it has no vectors" {
    try expectCause(checked_sum, vector_sum, "What stops A: bounds checks", 0.75, 0.75);
}

test "a check beside the work is seen, but the model gives it no cost" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    // By the model both turn once a cycle, for the sum. The clock says 1.2 cycles against 1.5, so with a run the check
    // is named as the cause, for 0% to 22%.
    const report = try compare(arena.allocator(), checked_sum, scalar_sum);
    for (report.findings) |one| try testing.expect(one.gap() <= 0.1 * report.cycles[0]);
    try testing.expect(report.mix[0].waste.get(.bounds_check) > 0);
    try testing.expectEqual(0, report.mix[1].waste.get(.bounds_check));
}

test "a real division" {
    try expectCause(divided, multiplied, "a real division", 0.5, 0.5);
}

test "a value on the stack" {
    try expectCause(on_stack, in_register, "values kept on the stack", 0.56, 0.56);
}

test "a call that the other side has inline" {
    try expectCause(called, inlined, "B has them inlined", 0, 0.48);
}

/// Another register for one of them, as another allocator would choose.
fn renamed(a: Allocator, text: S) !S {
    return mem.replaceOwned(u8, a, try mem.replaceOwned(u8, a, text, " w10", " w16"), " x10", " x16");
}

test "code that is the same gives no finding, with other registers too" {
    var arena: std.heap.ArenaAllocator = .init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const all = [_]S{
        vector_sum, scalar_sum, checked_sum, divided, multiplied, on_stack, in_register, called,
        inlined,
    };
    for (all) |text| {
        errdefer std.debug.print("{s}\n", .{text});
        for ([2]S{ text, try renamed(a, text) }) |other| {
            const report = try compare(a, text, other);
            try testing.expect(report.findings.len > 0);
            for (report.findings) |one| {
                try testing.expect(one.same_code);
                try testing.expectApproxEqAbs(one.a, one.b, 1e-6);
            }
        }
    }
}

const vector_sum =
    \\0000000000001000 <f>:
    \\    1000:  cbz x1, 0x1018
    \\    1004:  cmp x1, #0x8
    \\    1008:  b.hs 0x1024
    \\    100c:  mov x9, #0x0
    \\    1010:  mov w8, #0x0
    \\    1014:  b 0x1078
    \\    1018:  mov w8, #0x0
    \\    101c:  mov x0, x8
    \\    1020:  ret
    \\    1024:  and x9, x1, #0xfffffffffffffff8
    \\    1028:  add x8, x0, #0x10
    \\    102c:  movi.2d v0, #0000000000000000
    \\    1030:  mov w10, #0xe995
    \\    1034:  movk w10, #0x5bd1, lsl #16
    \\    1038:  dup.4s v1, w10
    \\    103c:  mov x10, x9
    \\    1040:  movi.2d v2, #0000000000000000
    \\    1044:  ldp q3, q4, [x8, #-0x10]
    \\    1048:  eor.16b v3, v3, v1
    \\    104c:  eor.16b v4, v4, v1
    \\    1050:  add.4s v0, v3, v0
    \\    1054:  add.4s v2, v4, v2
    \\    1058:  add x8, x8, #0x20
    \\    105c:  subs x10, x10, #0x8
    \\    1060:  b.ne 0x1044
    \\    1064:  add.4s v0, v2, v0
    \\    1068:  addv.4s s0, v0
    \\    106c:  fmov w8, s0
    \\    1070:  cmp x1, x9
    \\    1074:  b.eq 0x109c
    \\    1078:  sub x10, x1, x9
    \\    107c:  add x9, x0, x9, lsl #2
    \\    1080:  mov w11, #0xe995
    \\    1084:  movk w11, #0x5bd1, lsl #16
    \\    1088:  ldr w12, [x9], #0x4
    \\    108c:  eor w12, w12, w11
    \\    1090:  add w8, w12, w8
    \\    1094:  subs x10, x10, #0x1
    \\    1098:  b.ne 0x1088
    \\    109c:  mov x0, x8
    \\    10a0:  ret
;

const scalar_sum =
    \\0000000000001000 <f>:
    \\    1000:  cbz x1, 0x102c
    \\    1004:  mov x8, x0
    \\    1008:  mov w0, #0x0
    \\    100c:  mov w9, #0xe995
    \\    1010:  movk w9, #0x5bd1, lsl #16
    \\    1014:  ldr w10, [x8], #0x4
    \\    1018:  eor w10, w10, w9
    \\    101c:  add w0, w10, w0
    \\    1020:  subs x1, x1, #0x1
    \\    1024:  b.ne 0x1014
    \\    1028:  ret
    \\    102c:  mov w0, #0x0
    \\    1030:  ret
;

const checked_sum =
    \\0000000000001000 <f>:
    \\    1000:  cbz x1, 0x1040
    \\    1004:  mov x9, #0x0
    \\    1008:  mov w8, #0x0
    \\    100c:  mov w10, #0xe995
    \\    1010:  movk w10, #0x5bd1, lsl #16
    \\    1014:  ldr x11, [x2]
    \\    1018:  cmp x9, x11
    \\    101c:  b.hs 0x104c
    \\    1020:  ldr w11, [x0, x9, lsl #2]
    \\    1024:  eor w11, w11, w10
    \\    1028:  add w8, w11, w8
    \\    102c:  add x9, x9, #0x1
    \\    1030:  cmp x1, x9
    \\    1034:  b.ne 0x1014
    \\    1038:  mov x0, x8
    \\    103c:  ret
    \\    1040:  mov w8, #0x0
    \\    1044:  mov x0, x8
    \\    1048:  ret
    \\    104c:  brk #0x1
;

const divided =
    \\0000000000001000 <f>:
    \\    1000:  mov w8, #0x0
    \\    1004:  cbz x1, 0x101c
    \\    1008:  ldr w9, [x0], #0x4
    \\    100c:  udiv w9, w9, w2
    \\    1010:  add w8, w9, w8
    \\    1014:  subs x1, x1, #0x1
    \\    1018:  b.ne 0x1008
    \\    101c:  mov x0, x8
    \\    1020:  ret
;

const multiplied =
    \\0000000000001000 <f>:
    \\    1000:  cbz x1, 0x1030
    \\    1004:  mov x8, x0
    \\    1008:  mov w0, #0x0
    \\    100c:  mov w9, #0xcccd
    \\    1010:  movk w9, #0xcccc, lsl #16
    \\    1014:  ldr w10, [x8], #0x4
    \\    1018:  umull x10, w10, w9
    \\    101c:  lsr x10, x10, #35
    \\    1020:  add w0, w10, w0
    \\    1024:  subs x1, x1, #0x1
    \\    1028:  b.ne 0x1014
    \\    102c:  ret
    \\    1030:  mov w0, #0x0
    \\    1034:  ret
;

const on_stack =
    \\0000000000001000 <f>:
    \\    1000:  sub sp, sp, #0x10
    \\    1004:  mov x8, #0x2325
    \\    1008:  movk x8, #0x8422, lsl #16
    \\    100c:  movk x8, #0x9ce4, lsl #32
    \\    1010:  movk x8, #0xcbf2, lsl #48
    \\    1014:  str x8, [sp, #0x8]
    \\    1018:  cbz x1, 0x1040
    \\    101c:  mov x8, #0x1b3
    \\    1020:  movk x8, #0x100, lsl #32
    \\    1024:  ldr x9, [sp, #0x8]
    \\    1028:  ldrb w10, [x0], #0x1
    \\    102c:  eor x9, x9, x10
    \\    1030:  mul x9, x9, x8
    \\    1034:  str x9, [sp, #0x8]
    \\    1038:  subs x1, x1, #0x1
    \\    103c:  b.ne 0x1024
    \\    1040:  ldr x0, [sp, #0x8]
    \\    1044:  add sp, sp, #0x10
    \\    1048:  ret
;

const in_register =
    \\0000000000001000 <f>:
    \\    1000:  mov x8, x0
    \\    1004:  mov x0, #0x2325
    \\    1008:  movk x0, #0x8422, lsl #16
    \\    100c:  movk x0, #0x9ce4, lsl #32
    \\    1010:  movk x0, #0xcbf2, lsl #48
    \\    1014:  cbz x1, 0x1034
    \\    1018:  mov x9, #0x1b3
    \\    101c:  movk x9, #0x100, lsl #32
    \\    1020:  ldrb w10, [x8], #0x1
    \\    1024:  eor x10, x0, x10
    \\    1028:  mul x0, x10, x9
    \\    102c:  subs x1, x1, #0x1
    \\    1030:  b.ne 0x1020
    \\    1034:  ret
;

const called =
    \\0000000000001000 <f>:
    \\    1000:  cbz x1, 0x1038
    \\    1004:  stp x20, x19, [sp, #-0x20]!
    \\    1008:  stp x29, x30, [sp, #0x10]
    \\    100c:  add x29, sp, #0x10
    \\    1010:  mov x19, x1
    \\    1014:  mov x20, x0
    \\    1018:  mov w0, #0x0
    \\    101c:  ldr w1, [x20], #0x4
    \\    1020:  bl 0x1040
    \\    1024:  subs x19, x19, #0x1
    \\    1028:  b.ne 0x101c
    \\    102c:  ldp x29, x30, [sp, #0x10]
    \\    1030:  ldp x20, x19, [sp], #0x20
    \\    1034:  ret
    \\    1038:  mov w0, #0x0
    \\    103c:  ret
    \\0000000000001040 <mix>:
    \\    1040:  mov w8, #0x2d51
    \\    1044:  movk w8, #0xcc9e, lsl #16
    \\    1048:  mul w8, w1, w8
    \\    104c:  mov w9, #0x8000
    \\    1050:  movk w9, #0x16a8, lsl #16
    \\    1054:  mul w9, w1, w9
    \\    1058:  bfxil w9, w8, #17, #15
    \\    105c:  mov w8, #0x3593
    \\    1060:  movk w8, #0x1b87, lsl #16
    \\    1064:  mul w8, w9, w8
    \\    1068:  eor w8, w8, w0
    \\    106c:  ror w8, w8, #0x13
    \\    1070:  add w8, w8, w8, lsl #2
    \\    1074:  mov w9, #0x6b64
    \\    1078:  movk w9, #0xe654, lsl #16
    \\    107c:  add w0, w8, w9
    \\    1080:  ret
;

const inlined =
    \\0000000000001000 <f>:
    \\    1000:  mov w8, #0x0
    \\    1004:  cbz x1, 0x1054
    \\    1008:  mov w9, #0x2d51
    \\    100c:  movk w9, #0xcc9e, lsl #16
    \\    1010:  mov w10, #0x8000
    \\    1014:  movk w10, #0x16a8, lsl #16
    \\    1018:  mov w11, #0x3593
    \\    101c:  movk w11, #0x1b87, lsl #16
    \\    1020:  mov w12, #0x6b64
    \\    1024:  movk w12, #0xe654, lsl #16
    \\    1028:  ldr w13, [x0], #0x4
    \\    102c:  mul w14, w13, w9
    \\    1030:  mul w13, w13, w10
    \\    1034:  bfxil w13, w14, #17, #15
    \\    1038:  mul w13, w13, w11
    \\    103c:  eor w8, w13, w8
    \\    1040:  ror w8, w8, #0x13
    \\    1044:  add w8, w8, w8, lsl #2
    \\    1048:  add w8, w8, w12
    \\    104c:  subs x1, x1, #0x1
    \\    1050:  b.ne 0x1028
    \\    1054:  mov x0, x8
    \\    1058:  ret
;
