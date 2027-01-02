//! Post-emission x86-64 peephole optimizer. Runs on native functions after
//! `regalloc_check` proves register allocation and before module linking.
//! SFI functions are left verbatim.
const std = @import("std");
const Allocator = std.mem.Allocator;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const math = std.math;
const mem = std.mem;
const assert = std.debug.assert;
const testing = std.testing;
const common = @import("../common.zig");
const check = @import("../regalloc_check.zig");
const CpuFeatures = @import("../../cpu_features.zig").CpuFeatures;
const decode = @import("regalloc_decode.zig");
const image = @import("module.zig");
const jit = @import("../jit.zig");
const x86 = @import("../x86_64.zig");
const heap = std.heap;

const NONE: u32 = math.maxInt(u32);
const FP = check.FP;
const SP = check.SP;
const NO = check.NO;

pub const Rounding = enum { strict, contract };

pub const ColdBlock = struct {
    start_off: u32,
    end_off: u32,
};

pub const JumpTable = struct {
    lea_off: u32,
    jmp_off: u32,
    table_off: u32,
    targets: []const u32,
};

pub const FastReturnSwap = struct {
    pro_off: u32,
    fast_off: u32,
    fast_end: u32,
};

pub const ColdSplit = struct {
    /// Byte offset in `code` where the splittable cold tail begins, or `0` if unsplit.
    offset: u32 = 0,
    /// Cross-split `rel32` branches (both hot->cold and cold->hot) patched once hot and cold
    /// regions are placed separately by module linking.
    branches: *ArrayListUnmanaged(image.SplitBranch),
};

pub const Patches = struct {
    refs: []image.Relocation = &.{},
    landings: []common.Landing = &.{},
    cold_blocks: []const ColdBlock = &.{},
    jump_tables: []const JumpTable = &.{},
    fast_return_swap: ?FastReturnSwap = null,
    code_end: u32 = 0,
    split_cold: ?*ColdSplit = null,
    align_loops: bool = true,
    win: bool = true,
    /// Compiler-owned private spill-slot byte range `[spill_start, spill_end)` relative to body `rsp`.
    /// Callers setting a non-empty range guarantee that all addressable stack objects lie strictly below
    /// `spill_start`, so indexed accesses rooted below `spill_start` cannot alias private spill slots.
    /// Empty (`spill_start >= spill_end`) disables whole-function dead spill-store elimination.
    spill_start: u32 = 0,
    spill_end: u32 = 0,
};

const DecodedTable = struct {
    lea_idx: u32,
    jmp_idx: u32,
    targets: []u32,
    new_table_off: u32 = 0,
};

const Kind = enum(u3) { normal, jmp, jcc, opaque_run };

const Inst = struct {
    old_off: u32,
    len: u8,
    bytes: [15]u8 = undefined,
    kind: Kind = .normal,
    cc: u4 = 0,
    is_short: bool = false,
    target_idx: u32 = NONE,
    ref_idx: u32 = NONE,
    jt_idx: u32 = NONE,
    ref_delta: u8 = 0,
    step: check.Step = .{ .kind = .nop },
    dead: bool = false,
    pinned: bool = false,
    cold: bool = false,
    align16: bool = false,
    pad_before: u8 = 0,
    new_off: u32 = 0,

    fn currentLen(self: *const Inst) u32 {
        return switch (self.kind) {
            .jmp => if (self.is_short) 2 else 5,
            .jcc => if (self.is_short) 2 else 6,
            .normal, .opaque_run => self.len,
        };
    }
};

fn refWordIdx(ref: image.Relocation) u32 {
    return switch (ref) {
        inline else => |p| p.word_idx,
    };
}

fn setRefWordIdx(ref: *image.Relocation, idx: u32) void {
    switch (ref.*) {
        inline else => |*p| p.word_idx = idx,
    }
}

fn refInstStart(code: []const u8, ref: image.Relocation) ?u32 {
    return switch (ref) {
        .call => |p| if (p.word_idx >= 1) p.word_idx - 1 else null,
        .global => |p| if (p.target == .thread)
            p.word_idx
        else if (p.word_idx >= 3)
            p.word_idx - 3
        else
            null,
        .external => |p| if (p.word_idx >= 2 and
            p.word_idx <= code.len and
            code[p.word_idx - 2] == 0xff and
            (code[p.word_idx - 1] == 0x15 or code[p.word_idx - 1] == 0x25))
            p.word_idx - 2
        else if (p.word_idx >= 3)
            p.word_idx - 3
        else
            null,
        inline .function, .data => |p| if (p.word_idx >= 3) p.word_idx - 3 else null,
    };
}

fn isThreadRef(ref: image.Relocation) bool {
    return ref == .global and ref.global.target == .thread;
}

/// Canonical Intel multi-byte NOP encodings (1..9 bytes).
const nops = [9][]const u8{
    &.{0x90},
    &.{ 0x66, 0x90 },
    &.{ 0x0f, 0x1f, 0x00 },
    &.{ 0x0f, 0x1f, 0x40, 0x00 },
    &.{ 0x0f, 0x1f, 0x44, 0x00, 0x00 },
    &.{ 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00 },
    &.{ 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00 },
    &.{ 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00 },
    &.{ 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00 },
};

fn emitNopPad(out: *ArrayListUnmanaged(u8), a: Allocator, count: u8) !void {
    var rem: usize = count;
    while (rem > 0) {
        const chunk = @min(rem, nops.len);
        try out.appendSlice(a, nops[chunk - 1]);
        rem -= chunk;
    }
}

fn nextLive(items: []const Inst, start: usize) usize {
    var i = start + 1;
    while (i < items.len and items[i].dead) : (i += 1) {}
    return i;
}

fn prevLive(items: []const Inst, start: usize) ?usize {
    var i = start;
    while (i > 0) {
        i -= 1;
        if (!items[i].dead) return i;
    }
    return null;
}

fn isTrapInst(it: *const Inst) bool {
    return it.kind == .normal and it.step.kind == .trap;
}

/// Software breakpoint (`int3`, `0xcc`) is resumable: never a terminator or dead-flag sink.
fn isBreakpoint(it: *const Inst) bool {
    return it.kind == .normal and it.len == 1 and it.bytes[0] == 0xcc;
}

fn isUnconditionalTerm(it: *const Inst) bool {
    if (it.kind == .jmp) return true;
    if (isTrapInst(it)) return true;
    return switch (it.step.kind) {
        .ret, .trap, .jump_reg => true,
        .jump => true, // includes tail-call jmp rel32
        else => false,
    };
}

fn isBlockBoundary(it: *const Inst) bool {
    if (it.kind == .jmp or it.kind == .jcc) return true;
    if (isTrapInst(it) or isBreakpoint(it)) return true;
    return switch (it.step.kind) {
        .ret, .trap, .jump, .jump_reg, .cond => true,
        else => false,
    };
}

fn firstLive(items: []const Inst) usize {
    var i: usize = 0;
    while (i < items.len and items[i].dead) : (i += 1) {}
    return i;
}

fn killAndRedirect(
    items: []Inst,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
    idx: usize,
    next: usize,
) void {
    assert(idx < items.len);
    assert(next < items.len);
    assert(!items[idx].dead);
    assert(!items[next].dead);
    items[idx].dead = true;
    if (incoming[idx] != 0) {
        redirectTargets(items, landing_pads, tables, @intCast(idx), @intCast(next));
        incoming[next] +|= incoming[idx];
        incoming[idx] = 0;
    }
}

/// Rejects encodings where `regalloc_decode` omits operand-width, MMX, prefix, or high-byte/REX.B effects:
/// - `66 [REX] B8..BF` (16-bit `mov r16, imm16`: decoder consumes 4 bytes instead of 2)
/// - `REX.B 90` (`xchg r8, rax`: decoder treats `0x90` as `.nop`)
/// - prefixed `0xCC` breakpoints and prefixed `jmp`/`jcc` branches
/// - `0F 2A`/`0F 2C` without `F2`/`F3` (MMX `cvtpi2p*`/`cvttp*2pi`, not scalar GPR/XMM conversions)
/// - byte memory ops (`88`, `8A`, `38`, `86`, `F0 0F C0`, `F0 0F B0`) without REX and `reg >= 4` (AH/CH/DH/BH)
fn hasUnsupportedEncoding(bytes: []const u8) bool {
    var at: usize = 0;
    var has_66 = false;
    var has_lock = false;
    var has_f2_f3 = false;
    while (at < bytes.len) : (at += 1) switch (bytes[at]) {
        0x66 => has_66 = true,
        0xf0 => has_lock = true,
        0xf2, 0xf3 => has_f2_f3 = true,
        else => break,
    };
    if (at >= bytes.len) return true;
    var rex: ?u8 = null;
    if ((bytes[at] & 0xf0) == 0x40) {
        rex = bytes[at];
        at += 1;
        if (at >= bytes.len) return true;
    }
    const op = bytes[at];
    if (at > 0) {
        if (op == 0xcc or op == 0xeb or op == 0xe9 or (op >= 0x70 and op <= 0x7f)) return true;
        if (op == 0x0f and at + 1 < bytes.len and bytes[at + 1] >= 0x80 and bytes[at + 1] <= 0x8f) return true;
    }
    if (op == 0x0f and at + 1 < bytes.len and (bytes[at + 1] == 0x2a or bytes[at + 1] == 0x2c) and !has_f2_f3) {
        return true;
    }
    if (op == 0x90 and rex != null and (rex.? & 1) != 0) return true;
    if (has_66 and op >= 0xb8 and op <= 0xbf) return true;
    if (rex == null) {
        if (op == 0x88 or op == 0x8a or op == 0x38 or op == 0x86) {
            return at + 1 < bytes.len and ((bytes[at + 1] >> 3) & 7) >= 4;
        }
        if (has_lock and op == 0x0f and at + 2 < bytes.len) {
            const op2 = bytes[at + 1];
            if (op2 == 0xc0 or op2 == 0xb0) return ((bytes[at + 2] >> 3) & 7) >= 4;
        }
    }
    return false;
}

/// True for RIP-relative `mov r64, [rip+disp]` (`0x8b`), `lea r64, [rip+disp]` (`0x8d`),
/// or memory-indirect `call/jmp [rip+disp]` (`FF 15/25`).
fn isRipRelative(bytes: []const u8) bool {
    if (bytes.len >= 2 and bytes[0] == 0xff and (bytes[1] == 0x15 or bytes[1] == 0x25)) return true;
    var at: usize = 0;
    while (at < bytes.len and
        (bytes[at] == 0x66 or bytes[at] == 0xf0 or bytes[at] == 0xf2 or bytes[at] == 0xf3)) : (at += 1)
    {}
    if (at < bytes.len and (bytes[at] & 0xf0) == 0x40) at += 1;
    if (at + 1 >= bytes.len) return false;
    const op = bytes[at];
    return (op == 0x8b or op == 0x8d) and (bytes[at + 1] & 0xc7) == 0x05;
}

fn redirectTargets(items: []Inst, landing_pads: []u32, tables: []DecodedTable, from: u32, to: u32) void {
    for (items) |*it| {
        if (!it.dead and (it.kind == .jmp or it.kind == .jcc) and it.target_idx == from) {
            it.target_idx = to;
        }
    }
    for (landing_pads) |*pad| {
        if (pad.* == from) pad.* = to;
    }
    for (tables) |*tbl| {
        for (tbl.targets) |*t| {
            if (t.* == from) t.* = to;
        }
    }
}

fn recomputeIncoming(
    items: []const Inst,
    landing_pads: []const u32,
    tables: []const DecodedTable,
    incoming: []u32,
) void {
    @memset(incoming, 0);
    for (items) |it| {
        if (!it.dead and (it.kind == .jmp or it.kind == .jcc) and it.target_idx < items.len) {
            incoming[it.target_idx] +|= 1;
        }
    }
    for (landing_pads) |pad| {
        if (pad < items.len) incoming[pad] +|= 1;
    }
    for (tables) |tbl| {
        for (tbl.targets) |t| {
            if (t < items.len) incoming[t] +|= 1;
        }
    }
}

fn decodeStream(
    scratch: Allocator,
    code: []const u8,
    patches: Patches,
    landing_calls: []u32,
    landing_pads: []u32,
    tables: []DecodedTable,
) !?[]Inst {
    const code_len: usize = if (patches.code_end != 0) patches.code_end else code.len;
    if (code_len > code.len) return null;
    const ref_at = try scratch.alloc(u32, code_len);
    @memset(ref_at, NONE);
    for (patches.refs, 0..) |ref, k| {
        const start = refInstStart(code[0..code_len], ref) orelse return null;
        if (start >= code_len or ref_at[start] != NONE) return null;
        ref_at[start] = @intCast(k);
    }
    const jt_at = try scratch.alloc(u32, code_len);
    @memset(jt_at, NONE);
    for (patches.jump_tables, 0..) |jt, k| {
        if (jt.lea_off >= code_len or jt.jmp_off >= code_len or jt.table_off < code_len) return null;
        const table_bytes = math.mul(usize, jt.targets.len, 4) catch return null;
        if (jt.table_off > code.len or code.len - jt.table_off < table_bytes) return null;
        if (jt_at[jt.lea_off] != NONE or ref_at[jt.lea_off] != NONE) return null;
        jt_at[jt.lea_off] = @intCast(k);
    }
    const off_to_idx = try scratch.alloc(u32, code_len + 1);
    const end_to_idx = try scratch.alloc(u32, code_len + 1);
    @memset(off_to_idx, NONE);
    @memset(end_to_idx, NONE);

    const decoder = decode.Decoder{ .code = code[0..code_len] };
    var list: ArrayListUnmanaged(Inst) = .empty;
    var pos: u32 = 0;
    while (pos < code_len) {
        const idx: u32 = @intCast(list.items.len);
        off_to_idx[pos] = idx;
        const rk = ref_at[pos];
        if (rk != NONE and isThreadRef(patches.refs[rk])) {
            if (pos + image.thread_site > code_len) return null;
            try list.append(scratch, .{
                .old_off = pos,
                .len = image.thread_site,
                .kind = .opaque_run,
                .ref_idx = rk,
                .ref_delta = 0,
                .pinned = true,
            });
            pos += image.thread_site;
            end_to_idx[pos] = idx;
            continue;
        }
        const step = decoder.decode(pos) orelse return null;
        const n = step.next - pos;
        if (n == 0 or n > 15 or hasUnsupportedEncoding(code[pos..step.next])) return null;
        var it: Inst = .{
            .old_off = pos,
            .len = @intCast(n),
            .step = step,
        };
        @memcpy(it.bytes[0..n], code[pos..step.next]);
        const jtk = jt_at[pos];
        if (rk != NONE) {
            const delta = refWordIdx(patches.refs[rk]) - pos;
            if (delta >= n) return null;
            it.ref_idx = rk;
            it.ref_delta = @intCast(delta);
            it.pinned = true;
        } else if (jtk != NONE) {
            if (n != 7 or !isRipRelative(code[pos..step.next])) return null;
            it.jt_idx = jtk;
            it.pinned = true;
        } else if (step.kind == .call or isRipRelative(code[pos..step.next])) {
            // Unrelocated PC-relative call or RIP-relative address cannot be shifted or reordered safely.
            return null;
        } else if (step.kind == .jump) {
            assert((n == 2 and it.bytes[0] == 0xeb) or (n == 5 and it.bytes[0] == 0xe9));
            it.kind = .jmp;
            it.is_short = n == 2;
        } else if (step.kind == .cond) {
            assert((n == 2 and (it.bytes[0] & 0xf0) == 0x70) or
                (n == 6 and it.bytes[0] == 0x0f and (it.bytes[1] & 0xf0) == 0x80));
            it.kind = .jcc;
            it.is_short = n == 2;
            it.cc = if (n == 2) @intCast(it.bytes[0] & 0xf) else @intCast(it.bytes[1] & 0xf);
        }
        try list.append(scratch, it);
        pos = step.next;
        end_to_idx[pos] = idx;
    }
    const items = list.items;
    for (items) |*it| {
        if (it.kind == .jmp or it.kind == .jcc) {
            if (it.step.target < 0 or it.step.target >= code_len) return null;
            const t = off_to_idx[@intCast(it.step.target)];
            if (t == NONE or t >= items.len) return null;
            it.target_idx = t;
        }
    }
    for (patches.landings, 0..) |l, k| {
        if (l.returns > code_len or l.pad >= code_len) return null;
        const call_i = end_to_idx[l.returns];
        const pad_i = off_to_idx[l.pad];
        if (call_i == NONE or pad_i == NONE) return null;
        landing_calls[k] = call_i;
        landing_pads[k] = pad_i;
        items[call_i].pinned = true;
    }
    for (patches.jump_tables, 0..) |jt, k| {
        const lea_i = off_to_idx[jt.lea_off];
        const jmp_i = off_to_idx[jt.jmp_off];
        if (lea_i == NONE or jmp_i == NONE or items[jmp_i].step.kind != .jump_reg) return null;
        items[jmp_i].pinned = true;
        const targets = try scratch.alloc(u32, jt.targets.len);
        for (jt.targets, 0..) |t_off, e| {
            if (t_off >= code_len) return null;
            const ti = off_to_idx[t_off];
            if (ti == NONE or ti >= items.len) return null;
            targets[e] = ti;
        }
        tables[k] = .{ .lea_idx = lea_i, .jmp_idx = jmp_i, .targets = targets };
    }
    for (patches.cold_blocks) |cb| {
        if (cb.start_off >= cb.end_off or cb.end_off > code_len) return null;
        const s_idx = off_to_idx[cb.start_off];
        const e_idx = if (cb.end_off == code_len) @as(u32, @intCast(items.len)) else off_to_idx[cb.end_off];
        if (s_idx == NONE or e_idx == NONE or s_idx > e_idx) return null;
        for (items[s_idx..e_idx]) |*it| it.cold = true;
    }
    return items;
}

/// Control-flow peepholes: jump threading, fallthrough jump removal, branch-over-jump
/// inversion, and unreachable jump elimination after unconditional terminators.
fn controlFlow(items: []Inst, landing_pads: []u32, tables: []DecodedTable, incoming: []u32) void {
    for (0..8) |_| {
        var changed = false;
        recomputeIncoming(items, landing_pads, tables, incoming);
        for (items, 0..) |*it, i| {
            if (it.dead) continue;
            if (it.kind == .jmp or it.kind == .jcc) {
                var t = it.target_idx;
                for (0..16) |_| {
                    if (t >= items.len or t == i or items[t].dead) break;
                    if (items[t].kind != .jmp or items[t].ref_idx != NONE) break;
                    if (items[t].target_idx == t) break;
                    t = items[t].target_idx;
                }
                if (t != it.target_idx) {
                    it.target_idx = t;
                    changed = true;
                }
            }
        }
        for (tables) |*tbl| {
            for (tbl.targets) |*slot| {
                var t = slot.*;
                for (0..16) |_| {
                    if (t >= items.len or items[t].dead) break;
                    if (items[t].kind != .jmp or items[t].ref_idx != NONE) break;
                    if (items[t].target_idx == t) break;
                    t = items[t].target_idx;
                }
                if (t != slot.*) {
                    slot.* = t;
                    changed = true;
                }
            }
        }
        recomputeIncoming(items, landing_pads, tables, incoming);
        for (items, 0..) |*it, i| {
            if (it.dead) continue;
            if (it.kind == .jmp and it.ref_idx == NONE and !it.pinned) {
                const next = nextLive(items, i);
                if (next < items.len and it.target_idx == next) {
                    it.dead = true;
                    redirectTargets(items, landing_pads, tables, @intCast(i), @intCast(next));
                    changed = true;
                    continue;
                }
                if (incoming[i] == 0) {
                    if (prevLive(items, i)) |p| {
                        if (isUnconditionalTerm(&items[p])) {
                            it.dead = true;
                            changed = true;
                            continue;
                        }
                    }
                }
            } else if (it.kind == .jcc) {
                const next = nextLive(items, i);
                if (next < items.len and
                    items[next].kind == .jmp and
                    items[next].ref_idx == NONE and
                    !items[next].pinned and
                    incoming[next] == 0 and
                    it.target_idx == nextLive(items, next))
                {
                    it.cc ^= 1;
                    it.target_idx = items[next].target_idx;
                    items[next].dead = true;
                    changed = true;
                }
            }
        }
        if (!changed) break;
    }
}

const ScalarFp = struct {
    double: bool,
    op: u8,
    dst: u4,
    lhs: u4,
    rhs: u4,
};

fn matchScalarFp(it: *const Inst) ?ScalarFp {
    if (it.kind != .normal or it.ref_idx != NONE) return null;
    if (it.bytes[0] == 0xc5 or it.bytes[0] == 0xc4) {
        const c5 = it.bytes[0] == 0xc5;
        if (it.len != (if (c5) @as(u8, 4) else 5)) return null;
        const b1 = if (c5) @as(u8, 0x61) | (it.bytes[1] & 0x80) else it.bytes[1];
        const b2 = if (c5) it.bytes[1] & 0x7f else it.bytes[2];
        const op = if (c5) it.bytes[2] else it.bytes[3];
        const modrm = if (c5) it.bytes[3] else it.bytes[4];
        // Map 0F, X'=1 (no SIB), W=0, L=0, reg-reg.
        if ((b1 & 0x5f) != 0x41 or (b2 & 0x84) != 0 or modrm >> 6 != 3) return null;
        const pp = b2 & 3;
        if (pp != 2 and pp != 3) return null;
        if (op != 0x58 and op != 0x59 and op != 0x5c) return null;
        const dst: u4 = @intCast(((modrm >> 3) & 7) | ((~b1 >> 7 & 1) << 3));
        const lhs: u4 = @intCast((~b2 >> 3) & 0xf);
        const rhs: u4 = @intCast((modrm & 7) | ((~b1 >> 5 & 1) << 3));
        return .{ .double = pp == 3, .op = op, .dst = dst, .lhs = lhs, .rhs = rhs };
    }
    if (it.len < 4 or it.len > 5) return null;
    const prefix = it.bytes[0];
    if (prefix != 0xf2 and prefix != 0xf3) return null;
    var at: usize = 1;
    var rex: u8 = 0;
    if (it.bytes[at] & 0xf0 == 0x40) {
        if (it.bytes[at] & 8 != 0) return null;
        rex = it.bytes[at];
        at += 1;
    }
    if (at + 3 != it.len or it.bytes[at] != 0x0f) return null;
    const op = it.bytes[at + 1];
    if (op != 0x58 and op != 0x59 and op != 0x5c) return null;
    const modrm = it.bytes[at + 2];
    if (modrm >> 6 != 3) return null;
    const dst: u4 = @intCast(((modrm >> 3) & 7) | ((rex >> 2 & 1) << 3));
    const src: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
    return .{ .double = prefix == 0xf2, .op = op, .dst = dst, .lhs = dst, .rhs = src };
}

fn writeVexFma(it: *Inst, double: bool, opcode: u8, reg_d: u4, vvvv: u4, rm: u4) void {
    const b1: u8 = ((~(@as(u8, reg_d) >> 3) & 1) << 7) | 0x40 | ((~(@as(u8, rm) >> 3) & 1) << 5) | 2;
    const b2: u8 = (@as(u8, @intFromBool(double)) << 7) | ((~@as(u8, vvvv) & 0xf) << 3) | 1;
    it.bytes[0..5].* = .{ 0xc4, b1, b2, opcode, 0xc0 | (@as(u8, reg_d & 7) << 3) | (rm & 7) };
    it.len = 5;
    it.step = .{
        .kind = .op,
        .rd = FP + @as(u8, reg_d),
        .a = FP + @as(u8, reg_d),
        .b = FP + @as(u8, vvvv),
        .c = FP + @as(u8, rm),
    };
}

/// Bounded straight-line proof that scalar XMM/YMM register `r` is completely overwritten before any read.
/// When `need_full_ymm` is true, only VEX writes (not legacy SSE `movaps`/`pxor`/loads) count as a kill.
fn xmmDead(items: []const Inst, incoming: []const u32, start: usize, r: u4, need_full_ymm: bool) bool {
    const target: u8 = FP + @as(u8, r);
    var i = start;
    var steps: usize = 0;
    while (i < items.len and steps < 16) : (i += 1) {
        if (items[i].dead) continue;
        steps += 1;
        if (incoming[i] != 0) return false;
        const it = &items[i];
        if (it.kind != .normal or isBreakpoint(it)) return false;
        const s = it.step;
        switch (s.kind) {
            // Retain xmm0..xmm1 (SysV pair float return) and xmm6..xmm15 (Win64 callee-saved);
            // upper YMM halves are volatile on both SysV and Win64.
            .ret => return r >= 2 and r <= 5,
            .call, .call_reg, .jump, .jump_reg, .cond, .syscall, .trap => return false,
            else => {},
        }
        if (s.a == target or s.b == target or s.c == target) return false;
        if (s.rd == target) {
            // Only full-width overwrites kill the register; legacy scalar ops and VEX cvtsi2s*
            // preserve upper bits, and legacy SSE ops preserve bits 128..255 of YMM.
            const is_vex = it.bytes[0] == 0xc4 or it.bytes[0] == 0xc5 or it.bytes[0] == 0x62;
            const partial_vex_cvt = (it.bytes[0] == 0xc4 and
                it.len >= 4 and
                (it.bytes[1] & 0x1f) == 1 and
                it.bytes[3] == 0x2a) or
                (it.bytes[0] == 0xc5 and it.len >= 3 and it.bytes[2] == 0x2a) or
                (it.bytes[0] == 0x62 and it.len >= 5 and (it.bytes[1] & 0x07) == 1 and it.bytes[4] == 0x2a);
            if (is_vex and !partial_vex_cvt) return true;
            if (!need_full_ymm and (s.kind == .move or s.kind == .imm or s.kind == .load)) return true;
            return false;
        }
    }
    return false;
}

/// True only for plain 64-bit `movq [rsp + disp], imm32` stores (`48 c7 ...`).
fn matchPlainRspStoreImm64(it: *const Inst) ?i32 {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 8) return null;
    if (it.bytes[0] != 0x48 or it.bytes[1] != 0xc7) return null;
    if (it.step.kind != .store or
        it.step.width != 8 or
        it.step.base != SP or
        it.step.index != NO or
        it.step.a != NO or
        it.step.rd != NO or
        it.step.rd2 != NO or
        it.step.c != NO)
    {
        return null;
    }
    return mem.readInt(i32, it.bytes[it.len - 4 ..][0..4], .little);
}

fn writeMovImmU32(it: *Inst, dst: u4, imm: u32) void {
    assert(dst != 4);
    const low: u8 = dst & 7;
    var raw: [4]u8 = undefined;
    mem.writeInt(u32, &raw, imm, .little);
    if (dst >= 8) {
        it.bytes[0..6].* = .{ 0x41, 0xb8 | low, raw[0], raw[1], raw[2], raw[3] };
        it.len = 6;
    } else {
        it.bytes[0..5].* = .{ 0xb8 | low, raw[0], raw[1], raw[2], raw[3] };
        it.len = 5;
    }
    it.step = .{ .kind = .imm, .rd = dst, .imm = imm };
}

fn writeMovImm32(it: *Inst, dst: u4, imm: i32) void {
    assert(dst != 4);
    if (imm >= 0) {
        writeMovImmU32(it, dst, @intCast(imm));
        return;
    }
    const low: u8 = dst & 7;
    const rex: u8 = if (dst >= 8) 0x49 else 0x48;
    var raw: [4]u8 = undefined;
    mem.writeInt(i32, &raw, imm, .little);
    it.bytes[0..7].* = .{ rex, 0xc7, 0xc0 | low, raw[0], raw[1], raw[2], raw[3] };
    it.len = 7;
    it.step = .{ .kind = .imm, .rd = dst, .imm = @bitCast(@as(i64, imm)) };
}

/// True only for plain 64-bit `mov [rsp + disp], r64` stores (excludes `xchg`, `lock` RMWs, and `rsp` source).
fn isPlainRspStore64(it: *const Inst) bool {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 4 or it.bytes[1] != 0x89) return false;
    const rex = it.bytes[0];
    if (rex != 0x48 and rex != 0x49 and rex != 0x4c and rex != 0x4d) return false;
    return it.step.kind == .store and
        it.step.width == 8 and
        it.step.base == SP and
        it.step.index == NO and
        it.step.a < 16 and
        it.step.a != 4 and
        it.step.rd == NO and
        it.step.rd2 == NO and
        it.step.c == NO;
}

/// True only for plain 64-bit `mov r64, [rsp + disp]` loads (excludes memory-operand ALU ops).
fn isPlainRspLoad64(it: *const Inst) bool {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 4 or it.bytes[1] != 0x8b) return false;
    const rex = it.bytes[0];
    if (rex != 0x48 and rex != 0x49 and rex != 0x4c and rex != 0x4d) return false;
    return it.step.kind == .load and
        it.step.width == 8 and
        it.step.base == SP and
        it.step.index == NO and
        it.step.rd < 16 and
        it.step.rd != 4 and
        it.step.rd2 == NO and
        it.step.c == NO and
        !it.step.flags_out;
}

/// True only for 64-bit `add/or/and/sub/xor r64, [rsp + disp]` reading a plain stack slot.
fn isPlainRspAlu64(it: *const Inst) bool {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 4) return false;
    const rex = it.bytes[0];
    if (rex != 0x48 and rex != 0x4c) return false;
    switch (it.bytes[1]) {
        0x03, 0x0b, 0x23, 0x2b, 0x33 => {},
        else => return false,
    }
    return it.step.kind == .load and
        it.step.width == 8 and
        it.step.base == SP and
        it.step.index == NO and
        it.step.rd < 16 and
        it.step.rd != 4 and
        it.step.rd2 == NO and
        it.step.c == it.step.rd;
}

/// True only for 64-bit `cmp [rsp + disp], r64` (`0x39`) or `cmp r64, [rsp + disp]` (`0x3b`).
fn isPlainRspCmp64(it: *const Inst) bool {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 4) return false;
    const rex = it.bytes[0];
    if (rex != 0x48 and rex != 0x4c) return false;
    if (it.bytes[1] != 0x39 and it.bytes[1] != 0x3b) return false;
    return it.step.kind == .load and
        it.step.width == 8 and
        it.step.base == SP and
        it.step.index == NO and
        it.step.rd == NO and
        it.step.rd2 == NO and
        it.step.c < 16 and
        it.step.c != 4;
}

fn writeAluReg64(it: *Inst, op_rr: u8, dst: u4, src: u4) void {
    const rex: u8 = 0x48 | (@as(u8, src >> 3) << 2) | (dst >> 3);
    it.bytes[0..3].* = .{ rex, op_rr, 0xc0 | (@as(u8, src & 7) << 3) | (dst & 7) };
    it.len = 3;
    it.step = (decode.Decoder{ .code = it.bytes[0..3] }).decode(0).?;
}

/// Matches `cmp r64, 0` (`48/49 83 f8+r 00` or `48/49 81 f8+r 00*4`) and rewrites to 3-byte `test r64, r64`.
fn foldCmpZero(it: *Inst) bool {
    if (it.kind != .normal or it.pinned or it.ref_idx != NONE) return false;
    if (it.len != 4 and it.len != 7) return false;
    if (it.bytes[0] != 0x48 and it.bytes[0] != 0x49) return false;
    if ((it.bytes[2] & 0xf8) != 0xf8) return false;
    if (it.len == 4) {
        if (it.bytes[1] != 0x83 or it.bytes[3] != 0x00) return false;
    } else {
        if (it.bytes[1] != 0x81) return false;
        for (it.bytes[3..7]) |b| if (b != 0) return false;
    }
    const r: u4 = @intCast((it.bytes[2] & 7) | ((it.bytes[0] & 1) << 3));
    if (r == 4) return false;
    writeTestSelf(it, r, false);
    return true;
}

fn writeTestSelf(it: *Inst, reg: u4, width32: bool) void {
    assert(reg != 4);
    const low: u8 = reg & 7;
    const modrm: u8 = 0xc0 | (low << 3) | low;
    if (width32) {
        if (reg >= 8) {
            it.bytes[0..3].* = .{ 0x45, 0x85, modrm };
            it.len = 3;
        } else {
            it.bytes[0..2].* = .{ 0x85, modrm };
            it.len = 2;
        }
    } else {
        it.bytes[0..3].* = .{ if (reg >= 8) 0x4d else 0x48, 0x85, modrm };
        it.len = 3;
    }
    it.step = .{ .kind = .op, .a = reg, .b = reg, .flags_out = true };
}

fn writeMov64(it: *Inst, dst: u4, src: u4) void {
    const rex: u8 = 0x48 | (@as(u8, src >> 3) << 2) | (dst >> 3);
    it.bytes[0..3].* = .{ rex, 0x89, 0xc0 | (@as(u8, src & 7) << 3) | (dst & 7) };
    it.len = 3;
    it.step = .{ .kind = .move, .rd = dst, .a = src, .width = 8 };
}

fn matchMov64(it: *const Inst) ?struct { dst: u4, src: u4 } {
    if (it.kind != .normal or it.ref_idx != NONE or it.len != 3) return null;
    const rex = it.bytes[0];
    if (rex != 0x48 and rex != 0x49 and rex != 0x4c and rex != 0x4d) return null;
    if (it.bytes[1] != 0x89 or (it.bytes[2] >> 6) != 3) return null;
    const src: u4 = @intCast(((it.bytes[2] >> 3) & 7) | ((rex >> 2 & 1) << 3));
    const dst: u4 = @intCast((it.bytes[2] & 7) | ((rex & 1) << 3));
    if (dst == 4 or src == 4) return null;
    return .{ .dst = dst, .src = src };
}

fn matchMov32(it: *const Inst) ?struct { dst: u4, src: u4 } {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 2 or it.len > 3) return null;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        at = 1;
    }
    if (at + 2 != it.len or (rex & 0x0a) != 0) return null;
    if (it.bytes[at] != 0x89 or (it.bytes[at + 1] >> 6) != 3) return null;
    const src: u4 = @intCast(((it.bytes[at + 1] >> 3) & 7) | ((rex >> 2 & 1) << 3));
    const dst: u4 = @intCast((it.bytes[at + 1] & 7) | ((rex & 1) << 3));
    if (dst == 4 or src == 4) return null;
    return .{ .dst = dst, .src = src };
}

const RegMove = struct { dst: u4, src: u4, width32: bool };

fn matchRegMove(it: *const Inst) ?RegMove {
    if (matchMov64(it)) |m| return .{ .dst = m.dst, .src = m.src, .width32 = false };
    if (matchMov32(it)) |m| return .{ .dst = m.dst, .src = m.src, .width32 = true };
    return null;
}

/// Matches 5/6-byte `mov r32, 0` (`[REX(W=0)] B8..BF 00*4`) or 10-byte `mov r64, 0` (`REX(W=1) B8..BF 00*8`),
/// excluding RSP (`reg == 4`). Callers enforce `!it.pinned` where rewriting or deleting.
fn matchMovZero(it: *const Inst) ?u4 {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 5) return null;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        at = 1;
    }
    if (at >= it.len) return null;
    const op = it.bytes[at];
    if (op < 0xb8 or op > 0xbf) return null;
    const imm_len: usize = if ((rex & 8) != 0) 8 else 4;
    if (at + 1 + imm_len != it.len) return null;
    for (it.bytes[at + 1 .. it.len]) |b| if (b != 0) return null;
    const reg: u4 = @intCast((op - 0xb8) | ((rex & 1) << 3));
    if (reg == 4) return null;
    return reg;
}

/// Matches full 64-bit GPR zeroing (`xor r32/r64, r32/r64` or `mov r32/r64, 0`), excluding RSP and 16-bit forms.
fn matchGprZero(it: *const Inst) ?struct { reg: u4, sets_flags: bool } {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 2) return null;
    // `xor r32, r32` (2 bytes) or `[REX] xor r32/r64, r32/r64` (3 bytes).
    if (it.len == 2 and it.bytes[0] == 0x31 and (it.bytes[1] >> 6) == 3) {
        const reg: u4 = @intCast((it.bytes[1] >> 3) & 7);
        const rm: u4 = @intCast(it.bytes[1] & 7);
        if (reg == rm and reg != 4) return .{ .reg = reg, .sets_flags = true };
        return null;
    }
    if (it.len == 3 and (it.bytes[0] & 0xf0) == 0x40 and it.bytes[1] == 0x31 and (it.bytes[2] >> 6) == 3) {
        const rex = it.bytes[0];
        const reg: u4 = @intCast(((it.bytes[2] >> 3) & 7) | ((rex >> 2 & 1) << 3));
        const rm: u4 = @intCast((it.bytes[2] & 7) | ((rex & 1) << 3));
        if (reg == rm and reg != 4) return .{ .reg = reg, .sets_flags = true };
        return null;
    }
    if (matchMovZero(it)) |reg| return .{ .reg = reg, .sets_flags = false };
    return null;
}

/// Matches vector zeroing: VEX `vpxor`/`vxorps`/`vxorpd` (`full_ymm = true`, clears bits 0..255)
/// or legacy SSE `pxor`/`xorps`/`xorpd` (`full_ymm = false`, clears bits 0..127 only).
fn matchVecZero(it: *const Inst) ?struct { reg: u4, full_ymm: bool } {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 3) return null;
    if (it.bytes[0] == 0xc4 or it.bytes[0] == 0xc5) {
        const c5 = it.bytes[0] == 0xc5;
        if (it.len != (if (c5) @as(u8, 4) else 5)) return null;
        const b1 = if (c5) @as(u8, 0x61) | (it.bytes[1] & 0x80) else it.bytes[1];
        const b2 = if (c5) it.bytes[1] & 0x7f else it.bytes[2];
        const op = if (c5) it.bytes[2] else it.bytes[3];
        const modrm = if (c5) it.bytes[3] else it.bytes[4];
        if ((b1 & 0x5f) != 0x41 or (b2 & 0x80) != 0 or (modrm >> 6) != 3) return null;
        const pp = b2 & 3;
        if (!((op == 0xef and pp == 1) or (op == 0x57 and (pp == 0 or pp == 1)))) return null;
        const vvvv: u4 = @intCast((~b2 >> 3) & 0xf);
        const rm: u4 = @intCast((modrm & 7) | ((~b1 >> 5 & 1) << 3));
        if (vvvv != rm) return null;
        const dst: u4 = @intCast(((modrm >> 3) & 7) | ((~b1 >> 7 & 1) << 3));
        return .{ .reg = dst, .full_ymm = true };
    }
    var at: usize = 0;
    const has_66 = it.bytes[at] == 0x66;
    if (has_66) at += 1;
    var rex: u8 = 0;
    if (at < it.len and (it.bytes[at] & 0xf0) == 0x40) {
        rex = it.bytes[at];
        at += 1;
    }
    if (at + 3 != it.len or it.bytes[at] != 0x0f) return null;
    const op = it.bytes[at + 1];
    if (!((op == 0xef and has_66) or op == 0x57)) return null;
    const modrm = it.bytes[at + 2];
    if ((modrm >> 6) != 3) return null;
    const dst: u4 = @intCast(((modrm >> 3) & 7) | ((rex >> 2 & 1) << 3));
    const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
    if (dst != rm) return null;
    return .{ .reg = dst, .full_ymm = false };
}

/// True only for instructions that unconditionally overwrite all five condition-code flags (OF, SF, ZF, PF, CF).
/// Excludes variable shifts (no-op on count 0), `imul`/`mul`/`div`, `bt*`, `bsf`/`bsr`, `popcnt`, `andn`.
fn clobbersAllStatusFlags(it: *const Inst) bool {
    if (it.kind != .normal or it.len == 0) return false;
    var at: usize = 0;
    var has_66 = false;
    if (it.bytes[at] == 0x66) {
        has_66 = true;
        at += 1;
        if (at >= it.len) return false;
    }
    if (it.bytes[at] == 0xf0 or it.bytes[at] == 0xf2 or it.bytes[at] == 0xf3) return false;
    if (it.bytes[at] == 0xc4) {
        if (has_66 or it.len < 5) return false;
        return (it.bytes[1] & 0x1f) == 1 and (it.bytes[2] & 0x84) == 0 and (it.bytes[2] & 3) <= 1 and
            it.bytes[3] == 0x2e;
    }
    if (it.bytes[at] == 0xc5) {
        if (has_66 or it.len < 4) return false;
        return (it.bytes[1] & 4) == 0 and (it.bytes[1] & 3) <= 1 and it.bytes[2] == 0x2e;
    }
    if ((it.bytes[at] & 0xf0) == 0x40) {
        at += 1;
        if (at >= it.len) return false;
    }
    const op = it.bytes[at];
    if (op == 0x0f) return at + 1 < it.len and it.bytes[at + 1] == 0x2e;
    return switch (op) {
        0x01,
        0x03,
        0x08,
        0x09,
        0x0b,
        0x11,
        0x19,
        0x20,
        0x21,
        0x23,
        0x29,
        0x2b,
        0x31,
        0x33,
        0x38,
        0x39,
        0x3b,
        0x85,
        0xa8,
        => true,
        0x80, 0x81, 0x83 => blk: {
            if (at + 1 >= it.len) break :blk false;
            const ext = (it.bytes[at + 1] >> 3) & 7;
            break :blk ext <= 7;
        },
        0xf6, 0xf7 => blk: {
            if (at + 1 >= it.len) break :blk false;
            const ext = (it.bytes[at + 1] >> 3) & 7;
            break :blk ext == 0 or ext == 3;
        },
        else => false,
    };
}

/// Bounded proof that status flags (OF, SF, ZF, PF, CF) are never read after `start`.
fn flagsDead(items: []const Inst, start: usize) bool {
    var i = start;
    var steps: usize = 0;
    while (i < items.len and steps < 32) {
        if (items[i].dead) {
            i += 1;
            continue;
        }
        steps += 1;
        const it = &items[i];
        if (isBreakpoint(it)) return false;
        if (isTrapInst(it)) return true;
        switch (it.kind) {
            .opaque_run, .jcc => return false,
            .jmp => {
                if (it.ref_idx != NONE) return true; // tail call
                if (it.target_idx >= items.len) return false;
                i = it.target_idx;
                continue;
            },
            .normal => {},
        }
        if (it.step.flags_in) return false;
        switch (it.step.kind) {
            .ret, .trap, .call, .call_reg => return true,
            .cond, .jump_reg, .syscall => return false,
            .jump => return it.ref_idx != NONE,
            else => if (clobbersAllStatusFlags(it)) return true,
        }
        i += 1;
    }
    return false;
}

fn hasOp16Prefix(it: *const Inst) bool {
    for (it.bytes[0..it.len]) |b| {
        if (b == 0x66) return true;
        if (b != 0xf0 and b != 0xf2 and b != 0xf3) return false;
    }
    return false;
}

fn readsGpr(it: *const Inst, r: u4) bool {
    const reg: u8 = r;
    const s = it.step;
    if (s.a == reg or s.b == reg or s.c == reg or s.base == reg or s.index == reg) return true;
    // `lock cmpxchg16b` implicitly reads RDX (`rd2`) in addition to RBX/RCX/RAX.
    if (s.kind == .store and s.rd2 == reg) return true;
    return false;
}

/// True for unprefixed `bsf`/`bsr` (`[REX] 0F BC/BD`), which leave their destination unchanged on AMD64
/// (and undefined on Intel) when the source operand is zero, unlike `F3`-prefixed `tzcnt`/`lzcnt`.
fn isConditionalBitScan(it: *const Inst) bool {
    if (it.kind != .normal or it.len < 3) return false;
    var at: usize = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        at = 1;
        if (at + 2 >= it.len) return false;
    }
    return it.bytes[at] == 0x0f and (it.bytes[at + 1] == 0xbc or it.bytes[at + 1] == 0xbd);
}

/// True for GPRs that are volatile and never return values under the active ABI
/// (`rcx`, `r8..r11` on Win64; additionally `rsi`, `rdi` on SysV).
fn isVolatileNonReturnGpr(r: u4, win: bool) bool {
    return r == 1 or (r >= 8 and r <= 11) or (!win and (r == 6 or r == 7));
}

/// True only when `it` unconditionally overwrites all 64 bits of GPR `r` (caller separately checks `!readsGpr`).
fn isFullWriteGpr(it: *const Inst, r: u4) bool {
    if (it.kind != .normal or r == 4) return false;
    const reg: u8 = r;
    const s = it.step;
    if (s.rd != reg and s.rd2 != reg) return false;
    return switch (s.kind) {
        .move => s.width == 4 or s.width == 8,
        .mask => !hasOp16Prefix(it),
        .load => s.width == 4 or s.width == 8 or matchPlainRetargetLoad(it) != null,
        .imm, .pop => !hasOp16Prefix(it),
        .op => !hasOp16Prefix(it) and !isConditionalBitScan(it),
        .add => true,
        else => false,
    };
}

/// Bounded straight-line proof that GPR `r` is completely overwritten before any read (or dead at `ret`).
fn gprDead(items: []const Inst, incoming: []const u32, start: usize, r: u4, win: bool) bool {
    if (r == 4) return false;
    var i = start;
    var steps: usize = 0;
    while (i < items.len and steps < 16) : (i += 1) {
        if (items[i].dead) continue;
        steps += 1;
        if (incoming[i] != 0) return false;
        const it = &items[i];
        if (it.kind != .normal or isTrapInst(it) or isBreakpoint(it)) return false;
        switch (it.step.kind) {
            .ret => return isVolatileNonReturnGpr(r, win),
            .call, .call_reg, .jump, .jump_reg, .cond, .syscall, .trap => return false,
            else => {},
        }
        if (readsGpr(it, r)) return false;
        if (isFullWriteGpr(it, r)) return true;
    }
    return false;
}

const StraightState = struct {
    gpr_zero: u16 = 0,
    gpr_zext32: u16 = 0,
    xmm_zero: u16 = 0,
    ymm_zero: u16 = 0,
    eq_mask: [16]u16 = initEq(),

    fn initEq() [16]u16 {
        var m: [16]u16 = undefined;
        for (&m, 0..) |*slot, r| slot.* = @as(u16, 1) << @intCast(r);
        return m;
    }

    fn reset(self: *StraightState) void {
        self.gpr_zero = 0;
        self.gpr_zext32 = 0;
        self.xmm_zero = 0;
        self.ymm_zero = 0;
        self.eq_mask = initEq();
    }

    fn killGpr(self: *StraightState, r: u4) void {
        if (r == 4) return;
        const bit: u16 = @as(u16, 1) << r;
        self.gpr_zero &= ~bit;
        self.gpr_zext32 &= ~bit;
        for (&self.eq_mask) |*m| m.* &= ~bit;
        self.eq_mask[r] = bit;
        assert((self.eq_mask[r] & bit) != 0);
    }

    fn killVec(self: *StraightState, r: u4) void {
        const bit: u16 = @as(u16, 1) << r;
        self.xmm_zero &= ~bit;
        self.ymm_zero &= ~bit;
        assert((self.ymm_zero & ~self.xmm_zero) == 0);
    }

    fn recordMove64(self: *StraightState, dst: u4, src: u4) void {
        assert(dst != 4);
        assert(src != 4);
        const src_zero = (self.gpr_zero & (@as(u16, 1) << src)) != 0;
        const src_zext32 = (self.gpr_zext32 & (@as(u16, 1) << src)) != 0;
        self.killGpr(dst);
        const d_bit: u16 = @as(u16, 1) << dst;
        const class = self.eq_mask[src] | d_bit;
        var bits = class;
        while (bits != 0) {
            const k: u4 = @intCast(@ctz(bits));
            self.eq_mask[k] = class;
            bits &= bits - 1;
        }
        if (src_zero) self.gpr_zero |= d_bit;
        if (src_zext32) self.gpr_zext32 |= d_bit;
        assert((self.eq_mask[dst] & (@as(u16, 1) << src)) != 0);
        assert(self.eq_mask[dst] == self.eq_mask[src]);
    }

    fn invalidateStep(self: *StraightState, it: *const Inst) void {
        if (it.kind == .opaque_run or isUnconditionalTerm(it) or isBreakpoint(it)) {
            self.reset();
            return;
        }
        switch (it.step.kind) {
            .call, .call_reg, .syscall => {
                self.reset();
                return;
            },
            .vzeroupper => {
                self.ymm_zero |= self.xmm_zero;
                assert((self.ymm_zero & ~self.xmm_zero) == 0);
                return;
            },
            else => {},
        }
        for ([_]u8{ it.step.rd, it.step.rd2 }) |w| {
            if (w < 16 and w != 4) {
                self.killGpr(@intCast(w));
            } else if (w >= FP and w < FP + 16) {
                self.killVec(@intCast(w - FP));
            }
        }
    }
};

/// Returns the GPR `r` (`r != RSP`) when `it` is a provably 32-bit zero-extending write
/// leaving bits 32..63 guaranteed zero.
fn writesZeroExt32(it: *const Inst) ?u4 {
    if (it.kind != .normal or it.ref_idx != NONE or hasOp16Prefix(it)) return null;
    const s = it.step;
    if (s.rd >= 16 or s.rd == 4 or s.rd2 != NO or s.signed) return null;
    const dst: u4 = @intCast(s.rd);
    if (s.kind == .load and s.width == 4) return dst;
    if (matchFlagAlu(it)) |alu| {
        if (alu.width32) return alu.reg;
    }
    if (it.bytes[0] == 0xc4 and it.len >= 5 and (it.bytes[2] & 0x80) == 0 and s.kind == .op) {
        return dst;
    }
    var at: usize = 0;
    const has_f3 = it.bytes[0] == 0xf3;
    if (has_f3) at = 1;
    var rex: u8 = 0;
    if (at < it.len and (it.bytes[at] & 0xf0) == 0x40) {
        rex = it.bytes[at];
        at += 1;
    }
    if (at >= it.len) return null;
    const op = it.bytes[at];
    // `movzx r32/r64, r/m8` (`0F B6`) and `movzx r32/r64, r/m16` (`0F B7`) always zero upper bits.
    if (!has_f3 and op == 0x0f and at + 1 < it.len and (it.bytes[at + 1] == 0xb6 or it.bytes[at + 1] == 0xb7)) {
        return dst;
    }
    // `mov r32, imm32` (`[REX(W=0)] B8..BF imm32`).
    if (!has_f3 and (rex & 8) == 0 and op >= 0xb8 and op <= 0xbf and at + 5 == it.len) {
        return dst;
    }
    // 32-bit `popcnt`/`tzcnt`/`lzcnt` (`F3 [REX(W=0)] 0F B8/BC/BD`).
    if (has_f3 and (rex & 8) == 0 and op == 0x0f and at + 1 < it.len and
        (it.bytes[at + 1] == 0xb8 or it.bytes[at + 1] == 0xbc or it.bytes[at + 1] == 0xbd))
    {
        return dst;
    }
    return null;
}

/// Eliminates redundant zero-register writes (`xor r32/r64, r32/r64`, `mov r, 0`, `vpxor`/`pxor`),
/// redundant self-zero-extensions (`mov r32, r32` on an already 32-bit zero-extended GPR),
/// and redundant/copy-back 64-bit GPR moves across straight-line runs, `jcc` fallthrough, and
/// single-predecessor forward `jcc`/`jmp` targets (also propagating proven zero values from `test r, r; je/jne`).
fn redundantZeroAndCopyPass(
    scratch: Allocator,
    items: []Inst,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
) Allocator.Error!void {
    recomputeIncoming(items, landing_pads, tables, incoming);
    const entry = firstLive(items);
    const pred_idx = try scratch.alloc(u32, items.len);
    @memset(pred_idx, NONE);
    var saved: ArrayListUnmanaged(StraightState) = .empty;
    var st: StraightState = .{};
    var zero_test_reg: ?u4 = null;
    var killed_target = false;
    var prev_live: ?usize = null;
    for (items, 0..) |*it, i| {
        if (it.dead) continue;
        if (incoming[i] != 0) {
            const no_fallthrough = if (prev_live) |p| isUnconditionalTerm(&items[p]) else true;
            if (i != entry and incoming[i] == 1 and no_fallthrough and pred_idx[i] != NONE) {
                st = saved.items[pred_idx[i]];
            } else {
                st.reset();
            }
            zero_test_reg = null;
        }
        if (it.kind == .jcc) {
            if (it.target_idx > i and
                it.target_idx < items.len and
                incoming[it.target_idx] == 1 and
                pred_idx[it.target_idx] == NONE and
                saved.items.len < max_rsp_snapshots)
            {
                var snap = st;
                if (zero_test_reg) |r| {
                    if (it.cc == 0x4) {
                        snap.gpr_zero |= snap.eq_mask[r];
                        snap.gpr_zext32 |= snap.eq_mask[r];
                    }
                }
                pred_idx[it.target_idx] = @intCast(saved.items.len);
                try saved.append(scratch, snap);
            }
            if (zero_test_reg) |r| {
                if (it.cc == 0x5) {
                    st.gpr_zero |= st.eq_mask[r];
                    st.gpr_zext32 |= st.eq_mask[r];
                }
            }
            prev_live = i;
            continue;
        }
        if (it.kind == .jmp and it.ref_idx == NONE) {
            if (it.target_idx > i and
                it.target_idx < items.len and
                incoming[it.target_idx] == 1 and
                pred_idx[it.target_idx] == NONE and
                saved.items.len < max_rsp_snapshots)
            {
                pred_idx[it.target_idx] = @intCast(saved.items.len);
                try saved.append(scratch, st);
            }
            st.reset();
            zero_test_reg = null;
            prev_live = i;
            continue;
        }
        if (matchGprZero(it)) |z| {
            const bit: u16 = @as(u16, 1) << z.reg;
            const next = nextLive(items, i);
            if (!it.pinned and
                next < items.len and
                (st.gpr_zero & bit) != 0 and
                (!z.sets_flags or flagsDead(items, next)))
            {
                it.dead = true;
                if (incoming[i] != 0) {
                    if (incoming[i] == 1 and incoming[next] == 0 and pred_idx[next] == NONE) {
                        pred_idx[next] = pred_idx[i];
                    }
                    incoming[next] +|= incoming[i];
                    incoming[i] = 0;
                    killed_target = true;
                }
                continue;
            }
            st.killGpr(z.reg);
            st.gpr_zero |= bit;
            st.gpr_zext32 |= bit;
            if (z.sets_flags or (zero_test_reg != null and zero_test_reg.? == z.reg)) {
                zero_test_reg = null;
            }
            prev_live = i;
            continue;
        }
        if (matchVecZero(it)) |z| {
            const bit: u16 = @as(u16, 1) << z.reg;
            const known = if (z.full_ymm) (st.ymm_zero & bit) != 0 else (st.xmm_zero & bit) != 0;
            const next = nextLive(items, i);
            if (!it.pinned and next < items.len and known) {
                it.dead = true;
                if (incoming[i] != 0) {
                    if (incoming[i] == 1 and incoming[next] == 0 and pred_idx[next] == NONE) {
                        pred_idx[next] = pred_idx[i];
                    }
                    incoming[next] +|= incoming[i];
                    incoming[i] = 0;
                    killed_target = true;
                }
                continue;
            }
            st.xmm_zero |= bit;
            if (z.full_ymm) st.ymm_zero |= bit;
            prev_live = i;
            continue;
        }
        if (matchMov64(it)) |m| {
            const src_bit: u16 = @as(u16, 1) << m.src;
            const next = nextLive(items, i);
            if (!it.pinned and next < items.len and (st.eq_mask[m.dst] & src_bit) != 0) {
                it.dead = true;
                if (incoming[i] != 0) {
                    if (incoming[i] == 1 and incoming[next] == 0 and pred_idx[next] == NONE) {
                        pred_idx[next] = pred_idx[i];
                    }
                    incoming[next] +|= incoming[i];
                    incoming[i] = 0;
                    killed_target = true;
                }
                continue;
            }
            st.recordMove64(m.dst, m.src);
            if (zero_test_reg != null and zero_test_reg.? == m.dst) zero_test_reg = null;
            prev_live = i;
            continue;
        }
        if (matchMov32(it)) |m| {
            const bit: u16 = @as(u16, 1) << m.dst;
            const next = nextLive(items, i);
            if (m.dst == m.src and !it.pinned and next < items.len and (st.gpr_zext32 & bit) != 0) {
                it.dead = true;
                if (incoming[i] != 0) {
                    if (incoming[i] == 1 and incoming[next] == 0 and pred_idx[next] == NONE) {
                        pred_idx[next] = pred_idx[i];
                    }
                    incoming[next] +|= incoming[i];
                    incoming[i] = 0;
                    killed_target = true;
                }
                continue;
            }
            const src_zero = (st.gpr_zero & (@as(u16, 1) << m.src)) != 0;
            st.killGpr(m.dst);
            if (src_zero) st.gpr_zero |= bit;
            st.gpr_zext32 |= bit;
            if (zero_test_reg != null and zero_test_reg.? == m.dst) zero_test_reg = null;
            prev_live = i;
            continue;
        }
        if (matchTestSelf(it)) |t| {
            zero_test_reg = if (!t.width32 or (st.gpr_zext32 & (@as(u16, 1) << t.reg)) != 0) t.reg else null;
            st.invalidateStep(it);
            prev_live = i;
            continue;
        }
        const zext_dst = writesZeroExt32(it);
        if (it.kind != .normal or isBlockBoundary(it) or modifiesFlags(it)) {
            zero_test_reg = null;
        } else if (zero_test_reg) |r| {
            if (it.step.rd == r or it.step.rd2 == r) zero_test_reg = null;
        }
        st.invalidateStep(it);
        if (zext_dst) |r| st.gpr_zext32 |= @as(u16, 1) << r;
        prev_live = i;
    }
    if (killed_target) {
        // Resolve every branch/landing/jump-table target that landed on a deleted instruction in O(n).
        var cur: u32 = NONE;
        var k = items.len;
        while (k > 0) {
            k -= 1;
            if (!items[k].dead) cur = @intCast(k);
            pred_idx[k] = cur;
        }
        for (items) |*it| {
            if (!it.dead and (it.kind == .jmp or it.kind == .jcc) and it.target_idx < items.len) {
                assert(pred_idx[it.target_idx] != NONE);
                it.target_idx = pred_idx[it.target_idx];
            }
        }
        for (landing_pads) |*pad| {
            if (pad.* < items.len) {
                assert(pred_idx[pad.*] != NONE);
                pad.* = pred_idx[pad.*];
            }
        }
        for (tables) |*tbl| {
            for (tbl.targets) |*t| {
                if (t.* < items.len) {
                    assert(pred_idx[t.*] != NONE);
                    t.* = pred_idx[t.*];
                }
            }
        }
    }
}

/// Rewrites `it`'s `[rsp+disp]` 64-bit load or ALU/CMP register operand to `new_dst` and re-decodes.
fn rewriteRspMemOpReg(it: *Inst, new_op: u8, new_dst: u4) void {
    assert(new_dst != 4);
    assert(it.len >= 4);
    it.bytes[0] = 0x48 | (@as(u8, new_dst >> 3) << 2);
    it.bytes[1] = new_op;
    it.bytes[2] = (it.bytes[2] & 0xc7) | (@as(u8, new_dst & 7) << 3);
    it.step = (decode.Decoder{ .code = it.bytes[0..it.len] }).decode(0).?;
}

/// Retargets a single-destination 64-bit two-address ALU/shift op from `old_dst` to `new_dst`
/// (caller has verified `!readsGpr(it, new_dst)`).
fn retargetTwoAddrOp64(it: *Inst, old_dst: u4, new_dst: u4) bool {
    assert(old_dst != 4);
    assert(new_dst != 4);
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 3) return false;
    if (isPlainRspAlu64(it) and it.step.rd == old_dst) {
        rewriteRspMemOpReg(it, it.bytes[1], new_dst);
        return true;
    }
    const rex = it.bytes[0];
    if ((rex & 0xf8) != 0x48 or (rex & 2) != 0) return false;
    const op = it.bytes[1];
    const modrm = it.bytes[2];
    if ((modrm >> 6) != 3) return false;
    const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
    if (rm != old_dst) return false;
    switch (op) {
        0x01, 0x09, 0x21, 0x29, 0x31 => {
            if (it.len != 3) return false;
            const reg_op: u4 = @intCast(((modrm >> 3) & 7) | ((rex >> 2 & 1) << 3));
            if (reg_op == old_dst or reg_op == new_dst) return false;
        },
        0x81 => if (it.len != 6 or ((modrm >> 3) & 7) == 7 or (rex & 4) != 0) return false,
        0x83 => if (it.len != 4 or ((modrm >> 3) & 7) == 7 or (rex & 4) != 0) return false,
        0xc1 => {
            const ext = (modrm >> 3) & 7;
            if (it.len != 4 or (rex & 4) != 0 or (ext != 1 and ext != 4 and ext != 5 and ext != 7)) return false;
        },
        else => return false,
    }
    it.bytes[0] = (rex & 0xfe) | @as(u8, new_dst >> 3);
    it.bytes[2] = (modrm & 0xf8) | @as(u8, new_dst & 7);
    it.step = (decode.Decoder{ .code = it.bytes[0..it.len] }).decode(0).?;
    return true;
}

const RetargetLoadKind = enum {
    mov64,
    mov32,
    movzx8,
    movzx16,
    movsx8,
    movsx16,
    movsxd,
};

const PlainRetargetLoad = struct {
    kind: RetargetLoadKind,
    dst: u4,
    op_len: u8,
};

/// Matches any plain non-RIP GPR memory load or 32/64-bit `lea` whose destination register is
/// encoded in `REX.R` + `ModRM.reg`.
fn matchPlainRetargetLoad(it: *const Inst) ?PlainRetargetLoad {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 2) return null;
    const s = it.step;
    if (s.rd >= 16 or s.rd == 4 or s.rd2 != NO or s.c != NO) return null;
    if (s.flags_out or s.flags_in or s.flags_clobber) return null;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        at = 1;
        if (at >= it.len) return null;
    }
    const wide = (rex & 8) != 0;
    const op = it.bytes[at];
    const kind: RetargetLoadKind, const op_len: u8 = switch (op) {
        0x8b => blk: {
            if (s.kind != .load or s.signed) return null;
            if (wide and s.width == 8) break :blk .{ .mov64, 1 };
            if (!wide and s.width == 4) break :blk .{ .mov32, 1 };
            return null;
        },
        0x8d => blk: {
            if (s.kind != .add and s.kind != .op) return null;
            break :blk .{ if (wide) .mov64 else .mov32, 1 };
        },
        0x63 => blk: {
            if (s.kind != .load or !wide or !s.signed or s.width != 4) return null;
            break :blk .{ .movsxd, 1 };
        },
        0x0f => blk: {
            if (s.kind != .load or at + 2 >= it.len) return null;
            const op2 = it.bytes[at + 1];
            if (!wide and !s.signed and op2 == 0xb6 and s.width == 1) break :blk .{ .movzx8, 2 };
            if (!wide and !s.signed and op2 == 0xb7 and s.width == 2) break :blk .{ .movzx16, 2 };
            if (wide and s.signed and op2 == 0xbe and s.width == 1) break :blk .{ .movsx8, 2 };
            if (wide and s.signed and op2 == 0xbf and s.width == 2) break :blk .{ .movsx16, 2 };
            return null;
        },
        else => return null,
    };
    if (at + op_len >= it.len) return null;
    const modrm = it.bytes[at + op_len];
    const mod = modrm >> 6;
    const rm = modrm & 7;
    if (mod == 3 or (mod == 0 and rm == 5)) return null;
    const reg: u4 = @intCast(((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3));
    if (reg != s.rd) return null;
    return .{ .kind = kind, .dst = reg, .op_len = op_len };
}

fn loadZeroExt32(kind: RetargetLoadKind) bool {
    return switch (kind) {
        .mov32, .movzx8, .movzx16 => true,
        .mov64, .movsx8, .movsx16, .movsxd => false,
    };
}

fn loadExtIsIdentity(load_kind: RetargetLoadKind, ext_kind: RegExtendKind) bool {
    return switch (load_kind) {
        .movzx8 => ext_kind == .movzx8 or ext_kind == .movzx16 or ext_kind == .movsx16 or ext_kind == .movsxd,
        .movzx16 => ext_kind == .movzx16 or ext_kind == .movsxd,
        .movsx8 => ext_kind == .movsx8 or ext_kind == .movsx16 or ext_kind == .movsxd,
        .movsx16 => ext_kind == .movsx16 or ext_kind == .movsxd,
        .movsxd => ext_kind == .movsxd,
        .mov64, .mov32 => false,
    };
}

/// Retargets a matched plain non-RIP load's destination register to `new_dst` (`new_dst != RSP`),
/// preserving all addressing-mode bytes (`REX.W/X/B`, ModRM, SIB, displacement).
fn retargetPlainLoad(it: *Inst, op_len: u8, new_dst: u4) bool {
    assert(new_dst != 4);
    const has_rex = (it.bytes[0] & 0xf0) == 0x40;
    const op_at: usize = @intFromBool(has_rex);
    const tail: usize = it.len - op_at;
    assert(tail > op_len);
    const old_rex: u8 = if (has_rex) it.bytes[0] else 0x40;
    const new_rex: u8 = (old_rex & 0xfb) | (@as(u8, new_dst >> 3) << 2);
    var out: [15]u8 = undefined;
    if (new_rex != 0x40) {
        if (1 + tail > out.len) return false;
        out[0] = new_rex;
        @memcpy(out[1 .. 1 + tail], it.bytes[op_at..it.len]);
        out[1 + op_len] = (out[1 + op_len] & 0xc7) | (@as(u8, new_dst & 7) << 3);
        writeEncodedInst(it, out[0 .. 1 + tail]);
    } else {
        @memcpy(out[0..tail], it.bytes[op_at..it.len]);
        out[op_len] = (out[op_len] & 0xc7) | (@as(u8, new_dst & 7) << 3);
        writeEncodedInst(it, out[0..tail]);
    }
    return true;
}

fn writeAluReg(it: *Inst, op_rr: u8, dst: u4, src: u4, wide: bool) void {
    assert(dst != 4);
    assert(src != 4);
    const rex: u8 = (if (wide) @as(u8, 0x48) else 0x40) | (@as(u8, src >> 3) << 2) | (dst >> 3);
    const modrm: u8 = 0xc0 | (@as(u8, src & 7) << 3) | (dst & 7);
    if (rex != 0x40) {
        writeEncodedInst(it, &.{ rex, op_rr, modrm });
    } else {
        writeEncodedInst(it, &.{ op_rr, modrm });
    }
}

/// Backward pass eliminating dead 32/64-bit GPR moves, retargeting plain GPR loads / `lea` and
/// 2-address `mov; op; mov` chains directly into the final destination when the temporary dies,
/// forwarding dead-RHS moves into reg-reg ALU ops, folding `mov r1, r2; mov r3, r1`, and forwarding
/// dead-destination `mov r32/r64, src` into `test r, r`.
fn deadMovePass(items: []Inst, landing_pads: []u32, tables: []DecodedTable, incoming: []u32, win: bool) void {
    recomputeIncoming(items, landing_pads, tables, incoming);
    var i = items.len;
    while (i > 0) {
        i -= 1;
        const it = &items[i];
        if (it.dead or it.pinned) continue;
        if (matchPlainRetargetLoad(it)) |init_ld| {
            var ld = init_ld;
            var next = nextLive(items, i);
            // Terminates because every iteration advances `next` strictly forward to `after`.
            while (next < items.len and incoming[next] == 0 and !items[next].pinned) {
                const after = nextLive(items, next);
                const new_dst: u4 = blk: {
                    if (matchRegMove(&items[next])) |m2| {
                        if (m2.src == ld.dst and (!m2.width32 or loadZeroExt32(ld.kind))) {
                            break :blk m2.dst;
                        }
                    } else if (matchRegExtend(&items[next])) |ext| {
                        if (ext.src == ld.dst and loadExtIsIdentity(ld.kind, ext.kind)) {
                            break :blk ext.dst;
                        }
                    }
                    break;
                };
                if (new_dst == ld.dst) {
                    items[next].dead = true;
                    next = after;
                    continue;
                }
                if (after >= items.len or !gprDeadCfg(items, after, ld.dst, win)) break;
                if (!retargetPlainLoad(it, ld.op_len, new_dst)) break;
                items[next].dead = true;
                ld.dst = new_dst;
                next = after;
            }
            continue;
        }
        const m1 = matchRegMove(it) orelse continue;
        const next = nextLive(items, i);
        if (next >= items.len) continue;
        if (gprDead(items, incoming, next, m1.dst, win)) {
            killAndRedirect(items, landing_pads, tables, incoming, i, next);
            continue;
        }
        if (incoming[next] != 0 or items[next].pinned) continue;
        if (matchTestSelf(&items[next])) |t| {
            if (t.reg == m1.dst) {
                const after = nextLive(items, next);
                const narrows = m1.width32 and !t.width32;
                if (after < items.len and
                    gprDeadCfg(items, after, m1.dst, win) and
                    (!narrows or flagConsumersSafe(items, after, .zf_only)))
                {
                    writeTestSelf(&items[next], m1.src, m1.width32 or t.width32);
                    killAndRedirect(items, landing_pads, tables, incoming, i, next);
                    continue;
                }
            }
        }
        if (matchRegExtend(&items[next])) |ext| {
            if (ext.src == m1.dst) {
                const after = nextLive(items, next);
                if (ext.dst == m1.dst or (after < items.len and gprDeadCfg(items, after, m1.dst, win))) {
                    writeRegExtend(&items[next], ext.kind, ext.dst, m1.src);
                    killAndRedirect(items, landing_pads, tables, incoming, i, next);
                    continue;
                }
            }
        }
        {
            const after = nextLive(items, next);
            if (after < items.len and gprDeadCfg(items, after, m1.dst, win)) {
                if (retargetRegCmpOrTest(&items[next], m1.dst, m1.src, m1.width32)) {
                    killAndRedirect(items, landing_pads, tables, incoming, i, next);
                    continue;
                }
                if (matchRegRegAluOrCmp(&items[next])) |alu| {
                    if (!alu.is_cmp and
                        alu.rhs == m1.dst and
                        alu.lhs != m1.dst and
                        !(m1.width32 and alu.wide))
                    {
                        writeAluReg(&items[next], alu.r_rm_op - 2, alu.lhs, m1.src, alu.wide);
                        killAndRedirect(items, landing_pads, tables, incoming, i, next);
                        continue;
                    }
                }
            }
        }
        if (m1.width32) continue;
        if (matchMov64(&items[next])) |m2| {
            if (m2.src != m1.dst or m2.dst == m1.dst) continue;
            const after = nextLive(items, next);
            if (!gprDead(items, incoming, after, m1.dst, win)) continue;
            if (m2.dst == m1.src) {
                if (after < items.len) {
                    items[next].dead = true;
                    killAndRedirect(items, landing_pads, tables, incoming, i, after);
                }
            } else {
                writeMov64(&items[next], m2.dst, m1.src);
                killAndRedirect(items, landing_pads, tables, incoming, i, next);
            }
            continue;
        }
        // `mov r1, src; op64 r1, rhs; mov r2, r1` -> `mov r2, src; op64 r2, rhs` when `r1` dies.
        const mov2_idx = nextLive(items, next);
        if (mov2_idx < items.len and incoming[mov2_idx] == 0 and !items[mov2_idx].pinned) {
            if (matchMov64(&items[mov2_idx])) |m2| {
                if (m2.src == m1.dst and
                    m2.dst != m1.dst and
                    !readsGpr(&items[next], m2.dst) and
                    gprDead(items, incoming, nextLive(items, mov2_idx), m1.dst, win) and
                    retargetTwoAddrOp64(&items[next], m1.dst, m2.dst))
                {
                    items[mov2_idx].dead = true;
                    if (m1.src == m2.dst) {
                        killAndRedirect(items, landing_pads, tables, incoming, i, next);
                    } else {
                        writeMov64(it, m2.dst, m1.src);
                    }
                }
            }
        }
    }
}

const ShrImm = struct { reg: u4, wide: bool, imm: u8 };

fn matchShrImm(it: *const Inst) ?ShrImm {
    if (it.kind != .normal or it.ref_idx != NONE or (it.len != 3 and it.len != 4)) return null;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        if ((rex & 6) != 0) return null;
        at = 1;
    }
    if (at + 3 != it.len or it.bytes[at] != 0xc1) return null;
    const modrm = it.bytes[at + 1];
    if ((modrm >> 6) != 3 or ((modrm >> 3) & 7) != 5) return null;
    const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
    if (rm == 4) return null;
    return .{ .reg = rm, .wide = (rex & 8) != 0, .imm = it.bytes[at + 2] };
}

fn writeMovzxHigh8(it: *Inst, dst: u4, src: u4) void {
    assert(dst < 8 and dst != 4 and src < 4);
    writeEncodedInst(it, &.{ 0x0f, 0xb6, 0xc0 | (@as(u8, dst) << 3) | (@as(u8, src) + 4) });
}

fn writeMov32(it: *Inst, dst: u4, src: u4) void {
    assert(dst != 4 and src != 4);
    var stack: [16]u8 = undefined;
    var fba = heap.FixedBufferAllocator.init(&.{});
    var buf = ArrayListUnmanaged(u8).initBuffer(&stack);
    x86.enc.movReg32(&buf, fba.allocator(), @fromBackingInt(dst), @fromBackingInt(src)) catch unreachable;
    writeEncodedInst(it, buf.items);
}

fn writeShrImm32(it: *Inst, reg: u4, imm: u8) void {
    assert(reg != 4 and imm >= 1 and imm <= 31);
    var stack: [16]u8 = undefined;
    var fba = heap.FixedBufferAllocator.init(&.{});
    var buf = ArrayListUnmanaged(u8).initBuffer(&stack);
    x86.enc.shrImm32(&buf, fba.allocator(), @fromBackingInt(reg), imm) catch unreachable;
    writeEncodedInst(it, buf.items);
}

/// Folds dead-temporary byte-extraction shift chains (`[mov tmp, src;] shr tmp, 1..24; movzx dst, tmp_b`)
/// when status flags are dead:
/// - `imm == 8` with `src` in `rax..rbx` and `dst` in `rax..rdi` -> single 3-byte `movzx dst32, ah/ch/dh/bh`;
/// - `imm == 24` -> `[mov dst32, src32;] shr dst32, 24` (eliminating `movzx`);
/// - `imm` in `1..23` -> retargets into `dst32` and drops the dead temporary / 64-bit REX.W prefixes.
fn foldByteExtractPass(
    items: []Inst,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
    win: bool,
) void {
    recomputeIncoming(items, landing_pads, tables, incoming);
    for (items, 0..) |*it, i| {
        if (it.dead or it.pinned) continue;
        if (matchRegMove(it)) |m1| {
            const shr_i = nextLive(items, i);
            if (shr_i >= items.len or incoming[shr_i] != 0 or items[shr_i].pinned) continue;
            const shr = matchShrImm(&items[shr_i]) orelse continue;
            if (shr.reg != m1.dst or shr.imm == 0 or shr.imm > 24) continue;
            const ext_i = nextLive(items, shr_i);
            if (ext_i >= items.len or incoming[ext_i] != 0 or items[ext_i].pinned) continue;
            const ext = matchRegExtend(&items[ext_i]) orelse continue;
            if (ext.kind != .movzx8 or ext.src != m1.dst) continue;
            const after = nextLive(items, ext_i);
            if (after >= items.len or !flagsDead(items, after)) continue;
            if (ext.dst != m1.dst and !gprDeadCfg(items, after, m1.dst, win)) continue;
            if (shr.imm == 8 and m1.src < 4 and ext.dst < 8) {
                writeMovzxHigh8(&items[ext_i], ext.dst, m1.src);
                items[shr_i].dead = true;
                killAndRedirect(items, landing_pads, tables, incoming, i, ext_i);
                continue;
            }
            if (shr.imm == 24) {
                if (ext.dst == m1.src) {
                    writeShrImm32(&items[ext_i], ext.dst, 24);
                    items[shr_i].dead = true;
                    killAndRedirect(items, landing_pads, tables, incoming, i, ext_i);
                } else {
                    writeMov32(&items[shr_i], ext.dst, m1.src);
                    writeShrImm32(&items[ext_i], ext.dst, 24);
                    killAndRedirect(items, landing_pads, tables, incoming, i, shr_i);
                }
                continue;
            }
            if (ext.dst == m1.src) {
                writeShrImm32(&items[shr_i], ext.dst, shr.imm);
                writeRegExtend(&items[ext_i], .movzx8, ext.dst, ext.dst);
                killAndRedirect(items, landing_pads, tables, incoming, i, shr_i);
            } else if (ext.dst != m1.dst or shr.wide or !m1.width32) {
                const old_len: usize = @as(usize, it.len) + items[shr_i].len + items[ext_i].len;
                const new_len: usize = (2 + @as(usize, @intFromBool(ext.dst >= 8 or m1.src >= 8))) +
                    (3 + @as(usize, @intFromBool(ext.dst >= 8))) +
                    (3 + @as(usize, @intFromBool(ext.dst >= 4)));
                if (new_len < old_len or (new_len == old_len and ext.dst != m1.dst)) {
                    writeMov32(it, ext.dst, m1.src);
                    writeShrImm32(&items[shr_i], ext.dst, shr.imm);
                    writeRegExtend(&items[ext_i], .movzx8, ext.dst, ext.dst);
                }
            }
            continue;
        }
        if (matchShrImm(it)) |shr| {
            if (shr.imm != 8 and shr.imm != 24) continue;
            const ext_i = nextLive(items, i);
            if (ext_i >= items.len or incoming[ext_i] != 0 or items[ext_i].pinned) continue;
            const ext = matchRegExtend(&items[ext_i]) orelse continue;
            if (ext.kind != .movzx8 or ext.src != shr.reg) continue;
            const after = nextLive(items, ext_i);
            if (after >= items.len or !flagsDead(items, after)) continue;
            if (ext.dst != shr.reg and !gprDeadCfg(items, after, shr.reg, win)) continue;
            if (shr.imm == 8 and shr.reg < 4 and ext.dst < 8) {
                writeMovzxHigh8(&items[ext_i], ext.dst, shr.reg);
                killAndRedirect(items, landing_pads, tables, incoming, i, ext_i);
            } else if (shr.imm == 24) {
                if (ext.dst == shr.reg) {
                    writeShrImm32(it, ext.dst, 24);
                    items[ext_i].dead = true;
                } else {
                    writeMov32(it, ext.dst, shr.reg);
                    writeShrImm32(&items[ext_i], ext.dst, 24);
                }
            }
        }
    }
}

const RegExtendKind = enum { movsxd, movzx8, movzx16, movsx8, movsx16 };
const RegExtend = struct { kind: RegExtendKind, dst: u4, src: u4 };

/// Matches reg-reg `movsxd`, `movzx` (8/16 -> 32), and `movsx` (8/16 -> 64), excluding RSP and high-8-bit `ah..bh`.
fn matchRegExtend(it: *const Inst) ?RegExtend {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 3) return null;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        at = 1;
    }
    if ((rex & 2) != 0 or at + 1 >= it.len) return null;
    const wide = (rex & 8) != 0;
    const op = it.bytes[at];
    if (op == 0x63) {
        if (!wide or at + 2 != it.len) return null;
        const modrm = it.bytes[at + 1];
        if ((modrm >> 6) != 3) return null;
        const dst: u4 = @intCast(((modrm >> 3) & 7) | ((rex >> 2 & 1) << 3));
        const src: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
        if (dst == 4 or src == 4) return null;
        return .{ .kind = .movsxd, .dst = dst, .src = src };
    }
    if (op == 0x0f and at + 3 == it.len) {
        const op2 = it.bytes[at + 1];
        const modrm = it.bytes[at + 2];
        if ((modrm >> 6) != 3) return null;
        const dst: u4 = @intCast(((modrm >> 3) & 7) | ((rex >> 2 & 1) << 3));
        const src: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
        if (dst == 4 or src == 4) return null;
        if (!wide and op2 == 0xb6) {
            if (rex == 0 and (modrm & 7) >= 4) return null;
            return .{ .kind = .movzx8, .dst = dst, .src = src };
        }
        if (!wide and op2 == 0xb7) return .{ .kind = .movzx16, .dst = dst, .src = src };
        if (wide and op2 == 0xbe) return .{ .kind = .movsx8, .dst = dst, .src = src };
        if (wide and op2 == 0xbf) return .{ .kind = .movsx16, .dst = dst, .src = src };
    }
    return null;
}

fn writeRegExtend(it: *Inst, kind: RegExtendKind, dst: u4, src: u4) void {
    assert(dst != 4 and src != 4);
    var stack: [16]u8 = undefined;
    var fba = heap.FixedBufferAllocator.init(&.{});
    var buf = ArrayListUnmanaged(u8).initBuffer(&stack);
    const d: x86.Reg = @fromBackingInt(dst);
    const s: x86.Reg = @fromBackingInt(src);
    switch (kind) {
        .movsxd => x86.enc.movsxd(&buf, fba.allocator(), d, s) catch unreachable,
        .movzx8 => x86.enc.movzx8(&buf, fba.allocator(), d, s) catch unreachable,
        .movzx16 => x86.enc.movzx16(&buf, fba.allocator(), d, s) catch unreachable,
        .movsx8 => x86.enc.movsx8(&buf, fba.allocator(), d, s) catch unreachable,
        .movsx16 => x86.enc.movsx16(&buf, fba.allocator(), d, s) catch unreachable,
    }
    writeEncodedInst(it, buf.items);
}

/// Retargets a reg-reg or reg-imm 32/64-bit `cmp`/`test` from `old_reg` to `new_reg` when `old_reg` dies
/// immediately after `it` (preserving exact operand order and rejecting 32-bit zero-extending moves into 64-bit ops).
fn retargetRegCmpOrTest(it: *Inst, old_reg: u4, new_reg: u4, m1_width32: bool) bool {
    assert(old_reg != 4 and new_reg != 4);
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 2) return false;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        at = 1;
    }
    if ((rex & 2) != 0 or at + 1 >= it.len) return false;
    const wide = (rex & 8) != 0;
    if (m1_width32 and wide) return false;
    const op = it.bytes[at];
    const modrm = it.bytes[at + 1];
    if ((modrm >> 6) != 3) return false;

    var stack: [16]u8 = undefined;
    var fba = heap.FixedBufferAllocator.init(&.{});
    var buf = ArrayListUnmanaged(u8).initBuffer(&stack);
    const nr: x86.Reg = @fromBackingInt(new_reg);

    if ((op == 0x83 and at + 3 == it.len) or (op == 0x81 and at + 6 == it.len)) {
        if ((rex & 4) != 0 or ((modrm >> 3) & 7) != 7) return false;
        const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
        if (rm != old_reg) return false;
        const imm_val: i32 = if (op == 0x83)
            @as(i8, @bitCast(it.bytes[at + 2]))
        else
            mem.readInt(i32, it.bytes[at + 2 ..][0..4], .little);
        if (wide) {
            x86.enc.cmpImm64(&buf, fba.allocator(), nr, imm_val) catch unreachable;
        } else {
            x86.enc.cmpImm32(&buf, fba.allocator(), nr, imm_val) catch unreachable;
        }
        writeEncodedInst(it, buf.items);
        return true;
    }
    if (op == 0x39 and at + 2 == it.len) {
        const reg: u4 = @intCast(((modrm >> 3) & 7) | ((rex >> 2 & 1) << 3));
        const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
        if (reg == 4 or rm == 4 or (reg != old_reg and rm != old_reg)) return false;
        const new_lhs: x86.Reg = @fromBackingInt(if (rm == old_reg) new_reg else rm);
        const new_rhs: x86.Reg = @fromBackingInt(if (reg == old_reg) new_reg else reg);
        if (wide) {
            x86.enc.cmpReg64(&buf, fba.allocator(), new_lhs, new_rhs) catch unreachable;
        } else {
            x86.enc.cmpReg32(&buf, fba.allocator(), new_lhs, new_rhs) catch unreachable;
        }
        writeEncodedInst(it, buf.items);
        return true;
    }
    if (op == 0x85 and at + 2 == it.len) {
        const reg: u4 = @intCast(((modrm >> 3) & 7) | ((rex >> 2 & 1) << 3));
        const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
        if (reg == 4 or rm == 4 or (reg != old_reg and rm != old_reg)) return false;
        const new_dst: x86.Reg = @fromBackingInt(if (rm == old_reg) new_reg else rm);
        const new_src: x86.Reg = @fromBackingInt(if (reg == old_reg) new_reg else reg);
        if (wide) {
            x86.enc.testReg64(&buf, fba.allocator(), new_dst, new_src) catch unreachable;
        } else {
            x86.enc.testReg32(&buf, fba.allocator(), new_dst, new_src) catch unreachable;
        }
        writeEncodedInst(it, buf.items);
        return true;
    }
    if (op == 0xf7 and at + 6 == it.len) {
        if ((rex & 4) != 0 or ((modrm >> 3) & 7) != 0) return false;
        const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
        if (rm != old_reg) return false;
        const raw = mem.readInt(u32, it.bytes[at + 2 ..][0..4], .little);
        if (wide) {
            x86.enc.testImm64(&buf, fba.allocator(), nr, @bitCast(raw)) catch unreachable;
        } else {
            x86.enc.testImm32(&buf, fba.allocator(), nr, raw) catch unreachable;
        }
        writeEncodedInst(it, buf.items);
        return true;
    }
    return false;
}

/// If `it` is `add/or/and/sub/xor reg, imm8/imm32` (32-bit or 64-bit, `reg == zero_reg`), rewrites `it` to load the
/// folded constant directly into `zero_reg` (caller must verify flags are dead after `it`).
fn foldZeroImmAlu(it: *Inst, zero_reg: u4) bool {
    assert(zero_reg != 4);
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 3) return false;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        at = 1;
    }
    if ((rex & 6) != 0 or at + 2 >= it.len) return false;
    const wide = (rex & 8) != 0;
    const op = it.bytes[at];
    if (!((op == 0x83 and at + 3 == it.len) or (op == 0x81 and at + 6 == it.len))) return false;
    const modrm = it.bytes[at + 1];
    if ((modrm >> 6) != 3) return false;
    const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
    if (rm != zero_reg) return false;
    const ext = (modrm >> 3) & 7;
    if (ext != 0 and ext != 1 and ext != 4 and ext != 5 and ext != 6) return false;
    const raw: i32 = if (op == 0x83)
        @as(i8, @bitCast(it.bytes[at + 2]))
    else
        mem.readInt(i32, it.bytes[at + 2 ..][0..4], .little);
    if (wide) {
        if (ext == 5 and raw == math.minInt(i32)) return false;
        const val: i32 = switch (ext) {
            4 => 0,
            5 => -raw,
            else => raw,
        };
        writeMovImm32(it, zero_reg, val);
    } else {
        const uval: u32 = switch (ext) {
            4 => 0,
            5 => 0 -% @as(u32, @bitCast(raw)),
            else => @bitCast(raw),
        };
        writeMovImmU32(it, zero_reg, uval);
    }
    return true;
}

fn writeEncodedInst(it: *Inst, bytes: []const u8) void {
    assert(bytes.len > 0);
    assert(bytes.len <= 15);
    @memcpy(it.bytes[0..bytes.len], bytes);
    it.len = @intCast(bytes.len);
    it.step = (decode.Decoder{ .code = it.bytes[0..it.len] }).decode(0).?;
}

fn writeLeaBase(it: *Inst, width32: bool, dst: u4, base: u4, disp: i32) void {
    assert(dst != 4);
    assert(base != 4);
    var stack: [16]u8 = undefined;
    var fba = heap.FixedBufferAllocator.init(&.{});
    var buf = ArrayListUnmanaged(u8).initBuffer(&stack);
    const d: x86.Reg = @fromBackingInt(dst);
    const b: x86.Reg = @fromBackingInt(base);
    if (width32) {
        x86.enc.leaBase32(&buf, fba.allocator(), d, b, disp) catch unreachable;
    } else {
        x86.enc.leaBase64(&buf, fba.allocator(), d, b, disp) catch unreachable;
    }
    writeEncodedInst(it, buf.items);
}

fn writeLeaIndexedScaled(
    it: *Inst,
    width32: bool,
    dst: u4,
    base: u4,
    index: u4,
    scale: x86.enc.Scale,
    disp: i32,
) void {
    assert(dst != 4);
    assert(index != 4);
    if (width32) assert(base != 4);
    var stack: [16]u8 = undefined;
    var fba = heap.FixedBufferAllocator.init(&.{});
    var buf = ArrayListUnmanaged(u8).initBuffer(&stack);
    const d: x86.Reg = @fromBackingInt(dst);
    const b: x86.Reg = @fromBackingInt(base);
    const x: x86.Reg = @fromBackingInt(index);
    if (width32) {
        x86.enc.leaIndexed32(&buf, fba.allocator(), d, b, x, scale, disp) catch unreachable;
    } else {
        x86.enc.leaIndexed64(&buf, fba.allocator(), d, b, x, scale, disp) catch unreachable;
    }
    writeEncodedInst(it, buf.items);
}

fn writeLeaIndexed(it: *Inst, width32: bool, dst: u4, base: u4, index: u4) void {
    assert(base != 4);
    writeLeaIndexedScaled(it, width32, dst, base, index, .x1, 0);
}

fn matchPlainShlScale(it: *const Inst) ?struct { dst: u4, scale: x86.enc.Scale, wide: bool } {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 3 or it.len > 4) return null;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        at = 1;
    }
    if ((rex & 6) != 0 or at + 3 != it.len) return null;
    if (it.bytes[at] != 0xc1) return null;
    const modrm = it.bytes[at + 1];
    if ((modrm >> 6) != 3 or ((modrm >> 3) & 7) != 4) return null;
    const cnt = it.bytes[at + 2];
    if (cnt < 1 or cnt > 3) return null;
    const dst: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
    if (dst == 4) return null;
    return .{
        .dst = dst,
        .scale = @fromBackingInt(@as(u2, @intCast(cnt))),
        .wide = (rex & 8) != 0,
    };
}

fn matchPlainAddReg(it: *const Inst) ?struct { dst: u4, src: u4, wide: bool } {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 2 or it.len > 3) return null;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        at = 1;
    }
    if ((rex & 2) != 0 or at + 2 != it.len) return null;
    if (it.bytes[at] != 0x01) return null;
    const modrm = it.bytes[at + 1];
    if ((modrm >> 6) != 3) return null;
    const dst: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
    const src: u4 = @intCast(((modrm >> 3) & 7) | (((rex >> 2) & 1) << 3));
    if (dst == 4) return null;
    return .{ .dst = dst, .src = src, .wide = (rex & 8) != 0 };
}

/// Folds adjacent address arithmetic into single `lea` instructions before `foldLeaAndSpillLoadPass`:
/// 1. `shl dst, 1|2|3; add dst, base` -> `lea dst, [base + dst * (1<<k)]` (when flags are dead).
/// 2. `lea dst, [base + disp]; add dst, idx` -> `lea dst, [base + idx + disp]` (when flags are dead).
/// 3. `mov dst, src; lea dst, [...dst...]` -> `lea dst, [...src...]` (collapsing 3-op `mov+shl+add`).
fn combineLeaPass(
    items: []Inst,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
    win: bool,
) void {
    recomputeIncoming(items, landing_pads, tables, incoming);
    for (items, 0..) |*it, i| {
        if (it.dead or it.pinned or it.kind != .normal or it.ref_idx != NONE) continue;
        const next = nextLive(items, i);
        if (next >= items.len or incoming[next] != 0) continue;
        const n_it = &items[next];
        if (n_it.pinned or n_it.kind != .normal or n_it.ref_idx != NONE) continue;

        if (matchPlainShlScale(it)) |sh| {
            if (matchPlainAddReg(n_it)) |ad| {
                const after = nextLive(items, next);
                if (ad.wide == sh.wide and flagsDead(items, after)) {
                    if (ad.dst == sh.dst and ad.src != sh.dst and (sh.wide or ad.src != 4)) {
                        writeLeaIndexedScaled(n_it, !sh.wide, sh.dst, ad.src, sh.dst, sh.scale, 0);
                        killAndRedirect(items, landing_pads, tables, incoming, i, next);
                        continue;
                    } else if (ad.src == sh.dst and
                        ad.dst != sh.dst and
                        gprDeadCfg(items, after, sh.dst, win))
                    {
                        writeLeaIndexedScaled(n_it, !sh.wide, ad.dst, ad.dst, sh.dst, sh.scale, 0);
                        killAndRedirect(items, landing_pads, tables, incoming, i, next);
                        continue;
                    }
                }
            }
            if (sh.wide and isLea64(n_it) and !isRipRelative(n_it.bytes[0..n_it.len])) {
                if (matchAddrProducer(n_it)) |addr| {
                    if (!addr.needs_dead_flags and addr.index != null and addr.scale == .x1) {
                        const idx = addr.index.?;
                        const after = nextLive(items, next);
                        if (addr.base != idx and
                            (addr.base == sh.dst or idx == sh.dst) and
                            (addr.dst == sh.dst or gprDead(items, incoming, after, sh.dst, win)) and
                            flagsDead(items, after))
                        {
                            if (math.cast(i32, addr.disp)) |disp| {
                                const new_base = if (addr.base == sh.dst) idx else addr.base;
                                writeLeaIndexedScaled(n_it, false, addr.dst, new_base, sh.dst, sh.scale, disp);
                                killAndRedirect(items, landing_pads, tables, incoming, i, next);
                                continue;
                            }
                        }
                    }
                }
            }
            continue;
        }

        if (isLea64(it) and !isRipRelative(it.bytes[0..it.len])) {
            if (matchAddrProducer(it)) |addr| {
                if (!addr.needs_dead_flags and addr.index == null) {
                    if (matchPlainAddReg(n_it)) |ad| {
                        const after = nextLive(items, next);
                        if (ad.wide and flagsDead(items, after)) {
                            if (ad.dst == addr.dst and ad.src != addr.dst) {
                                if (math.cast(i32, addr.disp)) |disp| {
                                    var base = addr.base;
                                    var idx = ad.src;
                                    if (idx == 4) {
                                        if (base == 4) continue;
                                        idx = base;
                                        base = 4;
                                    }
                                    writeLeaIndexedScaled(n_it, false, addr.dst, base, idx, .x1, disp);
                                    killAndRedirect(items, landing_pads, tables, incoming, i, next);
                                    continue;
                                }
                            } else if (ad.src == addr.dst and
                                ad.dst != addr.dst and
                                gprDead(items, incoming, after, addr.dst, win))
                            {
                                if (math.cast(i32, addr.disp)) |disp| {
                                    writeLeaIndexedScaled(n_it, false, ad.dst, addr.base, ad.dst, .x1, disp);
                                    killAndRedirect(items, landing_pads, tables, incoming, i, next);
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    for (items, 0..) |*it, i| {
        if (it.dead or it.pinned or it.kind != .normal or it.ref_idx != NONE) continue;
        const m = matchMov64(it) orelse continue;
        if (m.dst == m.src) continue;
        const next = nextLive(items, i);
        if (next >= items.len or incoming[next] != 0) continue;
        const n_it = &items[next];
        if (n_it.pinned or !isLea64(n_it) or isRipRelative(n_it.bytes[0..n_it.len])) continue;
        const addr = matchAddrProducer(n_it) orelse continue;
        if (addr.needs_dead_flags or addr.dst != m.dst) continue;
        const disp = math.cast(i32, addr.disp) orelse continue;
        if (addr.index) |idx| {
            const new_base = if (addr.base == m.dst) m.src else addr.base;
            const new_idx = if (idx == m.dst) m.src else idx;
            if (new_base != addr.base or new_idx != idx) {
                writeLeaIndexedScaled(n_it, false, m.dst, new_base, new_idx, addr.scale, disp);
                killAndRedirect(items, landing_pads, tables, incoming, i, next);
            }
        } else if (addr.base == m.dst) {
            writeLeaBase(n_it, false, m.dst, m.src, disp);
            killAndRedirect(items, landing_pads, tables, incoming, i, next);
        }
    }
}

const AddrExpr = struct {
    dst: u4,
    base: u4,
    index: ?u4,
    scale: x86.enc.Scale,
    disp: i64,
    needs_dead_flags: bool,
};

fn matchAddrProducer(it: *const Inst) ?AddrExpr {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 3) return null;
    const rex = it.bytes[0];
    // 1. 64-bit `add base, idx` (`48/49/4c/4d 01 ModRM` with `mod == 3`, `rex.X == 0`).
    if (it.len == 3 and (rex & 0xf8) == 0x48 and (rex & 2) == 0 and it.bytes[1] == 0x01 and (it.bytes[2] >> 6) == 3) {
        const idx: u4 = @intCast(((it.bytes[2] >> 3) & 7) | ((rex >> 2 & 1) << 3));
        const base: u4 = @intCast((it.bytes[2] & 7) | ((rex & 1) << 3));
        if (base != 4 and idx != 4) {
            return .{
                .dst = base,
                .base = base,
                .index = idx,
                .scale = .x1,
                .disp = 0,
                .needs_dead_flags = true,
            };
        }
    }
    // 2. 64-bit `add/sub base, imm8/imm32` (`48/49 83 /0|/5 imm8` or `48/49 81 /0|/5 imm32`).
    if ((rex == 0x48 or rex == 0x49) and
        ((it.bytes[1] == 0x83 and it.len == 4) or (it.bytes[1] == 0x81 and it.len == 7)) and
        (it.bytes[2] >> 6) == 3)
    {
        const ext = (it.bytes[2] >> 3) & 7;
        const base: u4 = @intCast((it.bytes[2] & 7) | ((rex & 1) << 3));
        if (base != 4 and (ext == 0 or ext == 5)) {
            const raw: i32 = if (it.bytes[1] == 0x83)
                @as(i8, @bitCast(it.bytes[3]))
            else
                mem.readInt(i32, it.bytes[3..7], .little);
            return .{
                .dst = base,
                .base = base,
                .index = null,
                .scale = .x1,
                .disp = if (ext == 5) -@as(i64, raw) else @as(i64, raw),
                .needs_dead_flags = true,
            };
        }
    }
    // 3. 64-bit non-RIP `lea dst, [base + disp]` or `lea dst, [base + idx*scale + disp]`.
    if (isLea64(it)) {
        const s = it.step;
        if (s.rd < 16 and s.rd != 4 and s.base == NO and s.index == NO and (s.a < 16 or s.a == SP)) {
            const base: u4 = if (s.a == SP) 4 else @intCast(s.a);
            if (s.kind == .add and s.b == NO) {
                return .{
                    .dst = @intCast(s.rd),
                    .base = base,
                    .index = null,
                    .scale = .x1,
                    .disp = s.disp,
                    .needs_dead_flags = false,
                };
            }
            if (s.kind == .op and s.b < 16 and s.b != 4) {
                return .{
                    .dst = @intCast(s.rd),
                    .base = base,
                    .index = @intCast(s.b),
                    .scale = @fromBackingInt(@intCast(s.scale)),
                    .disp = s.disp,
                    .needs_dead_flags = false,
                };
            }
        }
    }
    return null;
}

const PlainMem = struct {
    is_store: bool,
    width: u8,
    signed: bool,
    reg: u4,
};

fn matchPlainBaseMem(it: *const Inst, base_reg: u4) ?PlainMem {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 2) return null;
    const s = it.step;
    if (s.base != base_reg or s.index != NO or s.rd2 != NO) return null;
    if (s.flags_out or s.flags_in or s.flags_clobber) return null;

    var at: usize = 0;
    const has_66 = it.bytes[at] == 0x66;
    if (has_66) {
        at += 1;
        if (at >= it.len) return null;
    }
    var rex: u8 = 0;
    if ((it.bytes[at] & 0xf0) == 0x40) {
        rex = it.bytes[at];
        at += 1;
        if (at >= it.len) return null;
    }
    const wide = (rex & 8) != 0;
    const op = it.bytes[at];

    if (s.kind == .load and s.rd < 16 and s.rd != 4 and s.c == NO) {
        if (has_66) return null;
        if (op == 0x8b and !s.signed and ((wide and s.width == 8) or (!wide and s.width == 4))) {
            return .{ .is_store = false, .width = s.width, .signed = false, .reg = @intCast(s.rd) };
        }
        if (op == 0x63 and wide and s.signed and s.width == 4) {
            return .{ .is_store = false, .width = 4, .signed = true, .reg = @intCast(s.rd) };
        }
        if (op == 0x0f and at + 1 < it.len) {
            const op2 = it.bytes[at + 1];
            if (!wide and !s.signed and ((op2 == 0xb6 and s.width == 1) or (op2 == 0xb7 and s.width == 2))) {
                return .{ .is_store = false, .width = s.width, .signed = false, .reg = @intCast(s.rd) };
            }
            if (wide and s.signed and ((op2 == 0xbe and s.width == 1) or (op2 == 0xbf and s.width == 2))) {
                return .{ .is_store = false, .width = s.width, .signed = true, .reg = @intCast(s.rd) };
            }
        }
        return null;
    }
    if (s.kind == .store and !s.store_imm and s.a < 16 and s.a != 4 and s.rd == NO and s.c == NO) {
        if (!has_66 and op == 0x89 and ((wide and s.width == 8) or (!wide and s.width == 4))) {
            return .{ .is_store = true, .width = s.width, .signed = false, .reg = @intCast(s.a) };
        }
        if (has_66 and !wide and op == 0x89 and s.width == 2) {
            return .{ .is_store = true, .width = 2, .signed = false, .reg = @intCast(s.a) };
        }
        if (!has_66 and !wide and op == 0x88 and s.width == 1) {
            return .{ .is_store = true, .width = 1, .signed = false, .reg = @intCast(s.a) };
        }
    }
    return null;
}

fn writeFoldedMem(it: *Inst, pm: PlainMem, addr: AddrExpr, total_disp: i32) void {
    var stack: [16]u8 = undefined;
    var fba = heap.FixedBufferAllocator.init(&.{});
    var buf = ArrayListUnmanaged(u8).initBuffer(&stack);
    const r: x86.Reg = @fromBackingInt(pm.reg);
    const b: x86.Reg = @fromBackingInt(addr.base);
    if (addr.index) |idx| {
        const x: x86.Reg = @fromBackingInt(idx);
        if (pm.is_store) {
            switch (pm.width) {
                8 => x86.enc.storeIndexed64(&buf, fba.allocator(), r, b, x, addr.scale, total_disp) catch unreachable,
                4 => x86.enc.storeIndexed32(&buf, fba.allocator(), r, b, x, addr.scale, total_disp) catch unreachable,
                2 => x86.enc.storeIndexed16(&buf, fba.allocator(), r, b, x, addr.scale, total_disp) catch unreachable,
                1 => x86.enc.storeIndexed8(&buf, fba.allocator(), r, b, x, addr.scale, total_disp) catch unreachable,
                else => unreachable,
            }
        } else if (pm.signed) {
            switch (pm.width) {
                4 => x86.enc.loadSextIndexed32(&buf, fba.allocator(), r, b, x, addr.scale, total_disp) catch
                    unreachable,
                2 => x86.enc.loadSextIndexed16(&buf, fba.allocator(), r, b, x, addr.scale, total_disp) catch
                    unreachable,
                1 => x86.enc.loadSextIndexed8(&buf, fba.allocator(), r, b, x, addr.scale, total_disp) catch unreachable,
                else => unreachable,
            }
        } else {
            switch (pm.width) {
                8 => x86.enc.loadIndexed64(&buf, fba.allocator(), r, b, x, addr.scale, total_disp) catch unreachable,
                4 => x86.enc.loadIndexed32(&buf, fba.allocator(), r, b, x, addr.scale, total_disp) catch unreachable,
                2 => x86.enc.loadIndexed16(&buf, fba.allocator(), r, b, x, addr.scale, total_disp) catch unreachable,
                1 => x86.enc.loadIndexed8Z(&buf, fba.allocator(), r, b, x, addr.scale, total_disp) catch unreachable,
                else => unreachable,
            }
        }
    } else if (pm.is_store) {
        switch (pm.width) {
            8 => x86.enc.storeBase64(&buf, fba.allocator(), r, b, total_disp) catch unreachable,
            4 => x86.enc.storeBase32(&buf, fba.allocator(), r, b, total_disp) catch unreachable,
            2 => x86.enc.storeBase16(&buf, fba.allocator(), r, b, total_disp) catch unreachable,
            1 => x86.enc.storeBase8(&buf, fba.allocator(), r, b, total_disp) catch unreachable,
            else => unreachable,
        }
    } else if (pm.signed) {
        switch (pm.width) {
            4 => x86.enc.loadSextBase32(&buf, fba.allocator(), r, b, total_disp) catch unreachable,
            2 => x86.enc.loadSextBase16(&buf, fba.allocator(), r, b, total_disp) catch unreachable,
            1 => x86.enc.loadSextBase8(&buf, fba.allocator(), r, b, total_disp) catch unreachable,
            else => unreachable,
        }
    } else {
        switch (pm.width) {
            8 => x86.enc.loadBase64(&buf, fba.allocator(), r, b, total_disp) catch unreachable,
            4 => x86.enc.loadBase32(&buf, fba.allocator(), r, b, total_disp) catch unreachable,
            2 => x86.enc.loadBase16(&buf, fba.allocator(), r, b, total_disp) catch unreachable,
            1 => x86.enc.loadBase8Z(&buf, fba.allocator(), r, b, total_disp) catch unreachable,
            else => unreachable,
        }
    }

    writeEncodedInst(it, buf.items);
}

const PlainGprLoad = struct {
    dst: u4,
    wide: bool,
    is_rsp: bool,
};

fn matchPlainGprLoad(it: *const Inst) ?PlainGprLoad {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 2) return null;
    const s = it.step;
    if (s.kind != .load or s.signed or s.rd >= 16 or s.rd == 4 or s.rd2 != NO or s.c != NO) return null;
    if (s.flags_out or s.flags_in or s.flags_clobber) return null;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        at = 1;
        if (at + 1 >= it.len) return null;
    }
    if (it.bytes[at] != 0x8b) return null;
    const wide = (rex & 8) != 0;
    if (wide != (s.width == 8) or (!wide and s.width != 4)) return null;
    const modrm = it.bytes[at + 1];
    const mod = modrm >> 6;
    const rm = modrm & 7;
    if (mod == 3 or (mod == 0 and rm == 5)) return null;
    return .{
        .dst = @intCast(s.rd),
        .wide = wide,
        .is_rsp = isPlainRspLoad64(it),
    };
}

/// Matches a plain zero-extending 8-bit load `movzbl r32, [mem]` (`[REX] 0F B6 /r`, non-RIP).
fn matchPlainByteLoad(it: *const Inst) ?u4 {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 3) return null;
    const s = it.step;
    if (s.kind != .load or s.signed or s.width != 1 or s.rd >= 16 or s.rd == 4 or s.rd2 != NO or s.c != NO) {
        return null;
    }
    if (s.flags_out or s.flags_in or s.flags_clobber) return null;
    var at: usize = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        if ((it.bytes[0] & 0x08) != 0) return null;
        at = 1;
        if (at + 2 >= it.len) return null;
    }
    if (it.bytes[at] != 0x0f or it.bytes[at + 1] != 0xb6) return null;
    const modrm = it.bytes[at + 2];
    const mod = modrm >> 6;
    const rm = modrm & 7;
    if (mod == 3 or (mod == 0 and rm == 5)) return null;
    return @intCast(s.rd);
}

const RegImmCmp = struct {
    reg: u4,
    wide: bool,
    imm: i32,
};

/// Matches `test r, r` (as `imm = 0`) or `cmp r, imm8/imm32` on a non-RSP GPR.
fn matchTestOrCmpImm(it: *const Inst) ?RegImmCmp {
    if (matchTestSelf(it)) |t| return .{ .reg = t.reg, .wide = !t.width32, .imm = 0 };
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 3 or it.len > 7) return null;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        if ((rex & 6) != 0) return null;
        at = 1;
        if (at + 2 >= it.len) return null;
    }
    const op = it.bytes[at];
    const modrm = it.bytes[at + 1];
    if ((modrm >> 6) != 3 or ((modrm >> 3) & 7) != 7) return null;
    const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
    if (rm == 4) return null;
    const wide = (rex & 8) != 0;
    if (op == 0x83 and at + 3 == it.len) {
        return .{ .reg = rm, .wide = wide, .imm = @as(i8, @bitCast(it.bytes[at + 2])) };
    }
    if (op == 0x81 and at + 6 == it.len) {
        return .{ .reg = rm, .wide = wide, .imm = mem.readInt(i32, it.bytes[at + 2 ..][0..4], .little) };
    }
    return null;
}

/// Rewrites `dst_it` into `cmp byte/dword/qword ptr [mem], imm`, reusing the memory operand bytes
/// of `load_it` (either 1-byte `0x8b` `mov` or 2-byte `0x0f 0xb6` `movzbl`).
fn writeMemCmpImm(dst_it: *Inst, load_it: *const Inst, width: u8, imm: i32) bool {
    const has_rex = (load_it.bytes[0] & 0xf0) == 0x40;
    const op_at: usize = @intFromBool(has_rex);
    const modrm_at: usize = op_at + @as(usize, if (width == 1) 2 else 1);
    assert(modrm_at < load_it.len);
    const addr_len: usize = load_it.len - modrm_at;
    const old_rex: u8 = if (has_rex) load_it.bytes[0] else 0x40;
    const new_rex: u8 = 0x40 | (old_rex & 0x03) | (if (width == 8) @as(u8, 0x08) else 0);
    const new_op: u8, const imm_len: usize = if (width == 1)
        .{ 0x80, 1 }
    else if (math.cast(i8, imm) != null)
        .{ 0x83, 1 }
    else
        .{ 0x81, 4 };
    const rex_len: usize = @intFromBool(new_rex != 0x40);
    const total_len: usize = rex_len + 1 + addr_len + imm_len;
    if (total_len > 15) return false;
    var out: [15]u8 = undefined;
    var p: usize = 0;
    if (rex_len != 0) {
        out[p] = new_rex;
        p += 1;
    }
    out[p] = new_op;
    p += 1;
    @memcpy(out[p .. p + addr_len], load_it.bytes[modrm_at..load_it.len]);
    out[p] = (out[p] & 0xc7) | (7 << 3);
    p += addr_len;
    if (width == 1) {
        out[p] = @intCast(imm);
    } else if (imm_len == 1) {
        out[p] = @bitCast(@as(i8, @intCast(imm)));
    } else {
        mem.writeInt(i32, out[p..][0..4], imm, .little);
    }
    writeEncodedInst(dst_it, out[0..total_len]);
    return true;
}

const RegRegAluCmp = struct {
    wide: bool,
    is_cmp: bool,
    /// Opcode for `op r, r/m` (`0x03`, `0x0b`, `0x23`, `0x2b`, `0x33`, `0x3b`).
    r_rm_op: u8,
    /// For ALU: destination (`lhs = lhs OP rhs`). For CMP: left operand (`lhs - rhs`).
    lhs: u4,
    /// For ALU: source operand. For CMP: right operand (`lhs - rhs`).
    rhs: u4,
};

fn matchRegRegAluOrCmp(it: *const Inst) ?RegRegAluCmp {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 2 or it.len > 3) return null;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        if ((rex & 2) != 0) return null;
        at = 1;
    }
    if (at + 2 != it.len) return null;
    const op = it.bytes[at];
    const modrm = it.bytes[at + 1];
    if ((modrm >> 6) != 3) return null;
    const reg_op: u4 = @intCast(((modrm >> 3) & 7) | ((rex >> 2 & 1) << 3));
    const rm_op: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
    if (reg_op == 4 or rm_op == 4) return null;
    const wide = (rex & 8) != 0;
    return switch (op) {
        0x01, 0x09, 0x21, 0x29, 0x31 => .{
            .wide = wide,
            .is_cmp = false,
            .r_rm_op = op + 2,
            .lhs = rm_op,
            .rhs = reg_op,
        },
        // `regalloc_decode.zig` only decodes 64-bit (`REX.W`) memory `cmp` (`0x39`/`0x3b`).
        0x39 => if (wide) .{
            .wide = true,
            .is_cmp = true,
            .r_rm_op = 0x3b,
            .lhs = rm_op,
            .rhs = reg_op,
        } else null,
        else => null,
    };
}

fn rewriteMemAluCmp(dst_it: *Inst, load_it: *const Inst, new_op: u8, reg_op: u4, wide: bool) bool {
    const has_rex = (load_it.bytes[0] & 0xf0) == 0x40;
    const op_at: usize = @intFromBool(has_rex);
    const tail: usize = load_it.len - op_at;
    assert(tail >= 2);
    const old_rex: u8 = if (has_rex) load_it.bytes[0] else 0x40;
    const new_rex: u8 = 0x40 |
        (old_rex & 0x03) |
        (if (wide) @as(u8, 0x08) else 0) |
        (if (reg_op >= 8) @as(u8, 0x04) else 0);
    var out: [15]u8 = undefined;
    var out_len: usize = 0;
    if (new_rex != 0x40) {
        if (1 + tail > out.len) return false;
        out[0] = new_rex;
        @memcpy(out[1 .. 1 + tail], load_it.bytes[op_at..load_it.len]);
        out[1] = new_op;
        out[2] = (out[2] & 0xc7) | (@as(u8, reg_op & 7) << 3);
        out_len = 1 + tail;
    } else {
        @memcpy(out[0..tail], load_it.bytes[op_at..load_it.len]);
        out[0] = new_op;
        out[1] = (out[1] & 0xc7) | (@as(u8, reg_op & 7) << 3);
        out_len = tail;
    }
    writeEncodedInst(dst_it, out[0..out_len]);
    return true;
}

const RegRegBmiVex = struct {
    wide: bool,
    dst: u4,
    /// Optional second source GPR (`vvvv` for `andn`/`bzhi`/`shlx`/`sarx`/`shrx`); `null` for unary ops.
    src2: ?u4,
    rm: u4,
    has_imm8: bool,
};

/// Matches a 3-byte VEX.LZ reg-reg BMI1/BMI2 GPR instruction (`andn`, `blsr`/`blsmsk`/`blsi`,
/// `bzhi`, `shlx`/`sarx`/`shrx`, `rorx`) whose `r/m` source can be replaced by a memory operand.
fn matchRegRegBmiVex(it: *const Inst) ?RegRegBmiVex {
    if (it.kind != .normal or it.ref_idx != NONE or (it.len != 5 and it.len != 6)) return null;
    if (it.bytes[0] != 0xc4) return null;
    const b1 = it.bytes[1];
    const b2 = it.bytes[2];
    const op = it.bytes[3];
    const modrm = it.bytes[4];
    // Require L=0, X=0 (`~X == 1`), and `mod == 3`.
    if ((b2 & 0x04) != 0 or (b1 & 0x40) == 0 or (modrm >> 6) != 3) return null;
    const map = b1 & 0x1f;
    const pp = b2 & 0x03;
    const wide = (b2 & 0x80) != 0;
    const r_bit: u8 = (~b1 >> 7) & 1;
    const b_bit: u8 = (~b1 >> 5) & 1;
    const vvvv: u4 = @intCast((~b2 >> 3) & 0xf);
    const reg: u4 = @intCast(((modrm >> 3) & 7) | (r_bit << 3));
    const rm: u4 = @intCast((modrm & 7) | (b_bit << 3));
    if (rm == 4) return null;
    if (map == 2 and it.len == 5) {
        if (pp == 0 and (op == 0xf2 or op == 0xf5)) {
            if (reg == 4) return null;
            return .{ .wide = wide, .dst = reg, .src2 = vvvv, .rm = rm, .has_imm8 = false };
        }
        if (pp == 0 and op == 0xf3) {
            const ext = (modrm >> 3) & 7;
            if (r_bit != 0 or (ext != 1 and ext != 2 and ext != 3) or vvvv == 4) return null;
            return .{ .wide = wide, .dst = vvvv, .src2 = null, .rm = rm, .has_imm8 = false };
        }
        if ((pp == 1 or pp == 2 or pp == 3) and op == 0xf7) {
            if (reg == 4) return null;
            return .{ .wide = wide, .dst = reg, .src2 = vvvv, .rm = rm, .has_imm8 = false };
        }
    }
    if (map == 3 and it.len == 6 and pp == 3 and vvvv == 0 and op == 0xf0) {
        if (reg == 4) return null;
        return .{ .wide = wide, .dst = reg, .src2 = null, .rm = rm, .has_imm8 = true };
    }
    return null;
}

/// Rewrites `dst_it` (a matched reg-reg 3-byte VEX BMI1/BMI2 op) into its memory-operand form,
/// splicing the `[mem]` ModRM/SIB/disp bytes and REX.X/B bits from `load_it` (`mov r, [mem]`).
fn rewriteMemBmiVex(dst_it: *Inst, load_it: *const Inst, has_imm8: bool) bool {
    const has_rex = (load_it.bytes[0] & 0xf0) == 0x40;
    const modrm_at: usize = @as(usize, @intFromBool(has_rex)) + 1;
    assert(modrm_at < load_it.len);
    const addr_len: usize = load_it.len - modrm_at;
    const old_rex: u8 = if (has_rex) load_it.bytes[0] else 0x40;
    const mem_x: u8 = (old_rex >> 1) & 1;
    const mem_b: u8 = old_rex & 1;
    if (load_it.step.index == NO and mem_x != 0) return false;
    const total_len: usize = 4 + addr_len + @as(usize, @intFromBool(has_imm8));
    if (total_len > 15) return false;
    var out: [15]u8 = undefined;
    out[0] = 0xc4;
    out[1] = (dst_it.bytes[1] & 0x9f) | ((1 - mem_x) << 6) | ((1 - mem_b) << 5);
    out[2] = dst_it.bytes[2];
    out[3] = dst_it.bytes[3];
    @memcpy(out[4 .. 4 + addr_len], load_it.bytes[modrm_at..load_it.len]);
    out[4] = (out[4] & 0xc7) | (dst_it.bytes[4] & 0x38);
    if (has_imm8) out[4 + addr_len] = dst_it.bytes[5];
    writeEncodedInst(dst_it, out[0..total_len]);
    return true;
}

/// Folds two-address `mov dst, src; add/sub dst, rhs/imm` and `mov dst, src; shl dst, 1` into
/// 3-operand `lea` whenever status flags are dead, folds dead-temporary plain GPR memory loads
/// directly into adjacent 32/64-bit `add`/`or`/`and`/`sub`/`xor`/`cmp`/BMI1/BMI2 instructions
/// (across CFG branches via `gprDeadCfg`), and folds dead-address `add`/`sub`/`lea` producers into
/// an adjacent plain base-displacement GPR load or store.
fn foldLeaAndSpillLoadPass(
    items: []Inst,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
    win: bool,
) void {
    recomputeIncoming(items, landing_pads, tables, incoming);
    for (items, 0..) |*it, i| {
        if (it.dead or it.pinned) continue;
        const next = nextLive(items, i);
        if (next >= items.len or incoming[next] != 0 or items[next].pinned or items[next].ref_idx != NONE) continue;
        const n_it = &items[next];
        if (n_it.kind != .normal) continue;

        // 1. Fold `mov tmp, [mem]; alu/cmp/test/bmi ...` into memory-operand ALU/CMP/BMI when `tmp` dies.
        if (matchPlainGprLoad(it)) |ld| {
            const after = nextLive(items, next);
            if (matchRegRegAluOrCmp(n_it)) |alu| {
                const width_ok = ld.wide == alu.wide or (ld.wide and !alu.wide and ld.is_rsp);
                if (width_ok and after < items.len and gprDeadCfg(items, after, ld.dst, win)) {
                    if (alu.rhs == ld.dst and alu.lhs != ld.dst) {
                        if (rewriteMemAluCmp(n_it, it, alu.r_rm_op, alu.lhs, alu.wide)) {
                            killAndRedirect(items, landing_pads, tables, incoming, i, next);
                            continue;
                        }
                    } else if (alu.is_cmp and alu.lhs == ld.dst and alu.rhs != ld.dst) {
                        if (rewriteMemAluCmp(n_it, it, 0x39, alu.rhs, alu.wide)) {
                            killAndRedirect(items, landing_pads, tables, incoming, i, next);
                            continue;
                        }
                    }
                }
            } else if (matchTestOrCmpImm(n_it)) |cmp| {
                const width_ok = ld.wide == cmp.wide or (ld.wide and !cmp.wide and ld.is_rsp);
                if (cmp.reg == ld.dst and width_ok and after < items.len and gprDeadCfg(items, after, ld.dst, win)) {
                    if (writeMemCmpImm(n_it, it, if (cmp.wide) 8 else 4, cmp.imm)) {
                        killAndRedirect(items, landing_pads, tables, incoming, i, next);
                        continue;
                    }
                }
            } else if (matchRegRegBmiVex(n_it)) |bmi| {
                const width_ok = ld.wide == bmi.wide or (ld.wide and !bmi.wide and ld.is_rsp);
                const tmp_dies = bmi.dst == ld.dst or (after < items.len and gprDeadCfg(items, after, ld.dst, win));
                if (width_ok and bmi.rm == ld.dst and bmi.src2 != ld.dst and tmp_dies) {
                    if (rewriteMemBmiVex(n_it, it, bmi.has_imm8)) {
                        killAndRedirect(items, landing_pads, tables, incoming, i, next);
                        continue;
                    }
                }
            }
            continue;
        }
        // 1b. Fold `movzbl tmp, [mem]; test/cmp tmp, imm8` into `cmp byte ptr [mem], imm8` when
        //     `tmp` dies and every reachable flag consumer is unsigned/equality (`b/ae/e/ne/be/a`).
        if (matchPlainByteLoad(it)) |dst8| {
            if (matchTestOrCmpImm(n_it)) |cmp| {
                const after = nextLive(items, next);
                if (cmp.reg == dst8 and cmp.imm >= 0 and cmp.imm <= 255 and after < items.len and
                    gprDeadCfg(items, after, dst8, win) and flagConsumersSafe(items, after, .unsigned_eq))
                {
                    if (writeMemCmpImm(n_it, it, 1, cmp.imm)) {
                        killAndRedirect(items, landing_pads, tables, incoming, i, next);
                        continue;
                    }
                }
            }
            continue;
        }

        // 2. Fold dead-address `add base, idx`, `add/sub base, imm`, or 64-bit non-RIP `lea` directly into
        //    an adjacent plain base-displacement GPR load or store (`[base + idx*scale + disp]`).
        if (matchAddrProducer(it)) |addr| {
            if (matchPlainBaseMem(n_it, addr.dst)) |pm| {
                const after = nextLive(items, next);
                const flags_ok = !addr.needs_dead_flags or flagsDead(items, after);
                const dst_dead = (!pm.is_store and pm.reg == addr.dst) or
                    (after < items.len and gprDeadCfg(items, after, addr.dst, win));
                const store_val_ok = !pm.is_store or pm.reg != addr.dst;
                if (flags_ok and dst_dead and store_val_ok) {
                    if (math.cast(i32, addr.disp + n_it.step.disp)) |total_disp| {
                        writeFoldedMem(n_it, pm, addr, total_disp);
                        killAndRedirect(items, landing_pads, tables, incoming, i, next);
                        continue;
                    }
                }
            }
        }

        // 2b. Fold `xor r, r` (or `mov r, 0`) + `add/or/and/sub/xor r, imm` into `mov r, imm` when flags are dead.
        if (matchGprZero(it)) |z| {
            if (flagsDead(items, nextLive(items, next)) and foldZeroImmAlu(n_it, z.reg)) {
                killAndRedirect(items, landing_pads, tables, incoming, i, next);
                continue;
            }
        }

        // 3. Fold `mov dst, src; add dst, rhs/imm`, `mov dst, src; sub dst, imm`, and
        //    `mov dst, src; shl dst, 1` into 3-op `lea`.
        const m = matchRegMove(it) orelse continue;
        if (n_it.len < 2 or !flagsDead(items, nextLive(items, next))) continue;
        var at: usize = 0;
        var rex: u8 = 0;
        if ((n_it.bytes[0] & 0xf0) == 0x40) {
            rex = n_it.bytes[0];
            at = 1;
            if (at + 1 >= n_it.len) continue;
        }
        const wide = (rex & 8) != 0;
        if (m.width32 and wide) continue;
        const op = n_it.bytes[at];
        const modrm = n_it.bytes[at + 1];
        if ((modrm >> 6) != 3 or (rex & 2) != 0) continue;
        const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
        if (rm != m.dst) continue;
        if (op == 0x01 and at + 2 == n_it.len) {
            const rhs: u4 = @intCast(((modrm >> 3) & 7) | ((rex >> 2 & 1) << 3));
            if (rhs != 4) {
                if (rhs == m.dst) {
                    writeLeaIndexed(n_it, !wide, m.dst, m.src, m.src);
                    killAndRedirect(items, landing_pads, tables, incoming, i, next);
                    continue;
                }
                if (wide and !m.width32) {
                    writeLeaIndexed(n_it, false, m.dst, m.src, rhs);
                    killAndRedirect(items, landing_pads, tables, incoming, i, next);
                    continue;
                }
            }
        }
        if (op == 0xc1 and at + 3 == n_it.len and n_it.bytes[at + 2] == 1 and
            (rex & 4) == 0 and ((modrm >> 3) & 7) == 4)
        {
            writeLeaIndexed(n_it, !wide, m.dst, m.src, m.src);
            killAndRedirect(items, landing_pads, tables, incoming, i, next);
            continue;
        }
        if ((op == 0x83 and at + 3 == n_it.len) or (op == 0x81 and at + 6 == n_it.len)) {
            if ((rex & 4) != 0) continue;
            const ext = (modrm >> 3) & 7;
            if (ext != 0 and ext != 5) continue;
            const raw_imm: i32 = if (op == 0x83)
                @as(i8, @bitCast(n_it.bytes[at + 2]))
            else
                mem.readInt(i32, n_it.bytes[at + 2 ..][0..4], .little);
            if (ext == 5 and raw_imm == math.minInt(i32)) continue;
            const disp: i32 = if (ext == 5) -raw_imm else raw_imm;
            writeLeaBase(n_it, !wide, m.dst, m.src, disp);
            killAndRedirect(items, landing_pads, tables, incoming, i, next);
            continue;
        }
    }
}

fn isColdTailTerm(it: *const Inst) bool {
    if (isTrapInst(it)) return true;
    return it.cold and isUnconditionalTerm(it) and it.jt_idx == NONE and it.step.kind != .jump_reg;
}

fn findColdBlockStart(items: []const Inst, incoming: []const u32, first_live: usize, end: usize) ?usize {
    assert(end < items.len);
    assert(isColdTailTerm(&items[end]));
    const require_cold = !isTrapInst(&items[end]);
    var s = end;
    var count: usize = 1;
    while (incoming[s] == 0) {
        const p = prevLive(items, s) orelse break;
        if (isBlockBoundary(&items[p])) break;
        if (items[p].jt_idx != NONE or items[p].step.kind == .jump_reg) return null;
        if (require_cold and !items[p].cold) break;
        s = p;
        count += 1;
        if (count > 64) return null;
    }
    return if (s == first_live) null else s;
}

const ColdRange = struct { start: usize, end: usize };

fn findTailLimit(live: []const Inst, inc: []const u32, entry: usize) usize {
    var tail_limit = live.len;
    while (prevLive(live, tail_limit)) |last| {
        if (!isColdTailTerm(&live[last])) break;
        const s = findColdBlockStart(live, inc, entry, last) orelse break;
        tail_limit = s;
    }
    return tail_limit;
}

fn hasInlineCold(live: []const Inst, entry: usize) bool {
    var seen_cold = false;
    var i = entry;
    while (i < live.len) : (i += 1) {
        if (live[i].dead) continue;
        if (isColdTailTerm(&live[i]) or live[i].cold) {
            seen_cold = true;
        } else if (seen_cold) {
            return true;
        }
    }
    return false;
}

fn applyColdOutline(
    live: []Inst,
    moved: []const bool,
    ranges: []const ColdRange,
    reordered: []Inst,
    old_to_new: []u32,
    landing_calls: []u32,
    landing_pads: []u32,
    tables: []DecodedTable,
) []Inst {
    assert(ranges.len > 0);
    @memset(old_to_new[0..live.len], NONE);
    var live_count: usize = 0;
    var new_len: usize = 0;
    for (live, 0..) |it, k| {
        if (it.dead) continue;
        live_count += 1;
        if (moved[k]) continue;
        old_to_new[k] = @intCast(new_len);
        reordered[new_len] = it;
        new_len += 1;
    }
    var prev_end: usize = 0;
    for (ranges, 0..) |r, ri| {
        assert(r.start <= r.end);
        if (ri > 0) assert(prev_end < r.start);
        prev_end = r.end;
        for (r.start..r.end + 1) |k| {
            if (live[k].dead) continue;
            assert(moved[k]);
            assert(old_to_new[k] == NONE);
            old_to_new[k] = @intCast(new_len);
            reordered[new_len] = live[k];
            new_len += 1;
        }
    }
    assert(new_len == live_count);
    for (reordered[0..new_len]) |*it| {
        if (it.kind == .jmp or it.kind == .jcc) {
            assert(it.target_idx < live.len);
            const mapped = old_to_new[it.target_idx];
            assert(mapped != NONE);
            assert(mapped < new_len);
            it.target_idx = mapped;
        }
    }
    for (landing_calls) |*c| {
        assert(c.* < live.len);
        const mapped = old_to_new[c.*];
        assert(mapped != NONE);
        assert(mapped < new_len);
        c.* = mapped;
    }
    for (landing_pads) |*p| {
        assert(p.* < live.len);
        const mapped = old_to_new[p.*];
        assert(mapped != NONE);
        assert(mapped < new_len);
        p.* = mapped;
    }
    for (tables) |*tbl| {
        assert(tbl.lea_idx < live.len and tbl.jmp_idx < live.len);
        tbl.lea_idx = old_to_new[tbl.lea_idx];
        tbl.jmp_idx = old_to_new[tbl.jmp_idx];
        assert(tbl.lea_idx < new_len and tbl.jmp_idx < new_len);
        for (tbl.targets) |*t| {
            assert(t.* < live.len);
            const mapped = old_to_new[t.*];
            assert(mapped != NONE and mapped < new_len);
            t.* = mapped;
        }
    }
    @memcpy(live[0..new_len], reordered[0..new_len]);
    return live[0..new_len];
}

/// Relocates inline cold blocks (trap blocks ending in `ud2` and marked cold blocks ending in an
/// unconditional terminator) to the tail of the function so hot paths fall straight through without
/// taken branches or cold I-cache bytes.
fn outlineColdBlocks(
    scratch: Allocator,
    items: []Inst,
    landing_calls: []u32,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
    outlined: *bool,
) Allocator.Error![]Inst {
    var live = items;
    const initial_entry = firstLive(live);
    if (initial_entry >= live.len or !hasInlineCold(live, initial_entry)) return live;

    const moved = try scratch.alloc(bool, items.len);
    const keep_hot = try scratch.alloc(bool, items.len);
    const old_to_new = try scratch.alloc(u32, items.len);
    const reordered = try scratch.alloc(Inst, items.len);

    for (0..4) |_| {
        const inc = incoming[0..live.len];
        recomputeIncoming(live, landing_pads, tables, inc);
        const entry = firstLive(live);
        if (entry >= live.len) break;

        const tail_limit = findTailLimit(live, inc, entry);
        if (tail_limit <= entry) break;

        @memset(moved[0..live.len], false);
        @memset(keep_hot[0..live.len], false);
        var ranges: ArrayListUnmanaged(ColdRange) = .empty;

        var i = entry;
        while (i < tail_limit) : (i += 1) {
            if (live[i].dead or !isColdTailTerm(&live[i])) continue;
            const s = findColdBlockStart(live, inc, entry, i) orelse continue;
            var blocked = false;
            for (s..i + 1) |k| {
                if (!live[k].dead and keep_hot[k]) {
                    blocked = true;
                    break;
                }
            }
            if (blocked) continue;
            const prev = prevLive(live, s) orelse continue;
            const after = nextLive(live, i);
            if (after >= tail_limit) continue;
            if (live[prev].kind == .jcc and
                !live[prev].pinned and
                !live[prev].cold and
                live[prev].target_idx == after)
            {
                live[prev].cc ^= 1;
                live[prev].target_idx = @intCast(s);
                keep_hot[after] = true;
            } else if ((isUnconditionalTerm(&live[prev]) or isTrapInst(&live[prev])) and inc[s] != 0) {
                // Reachable inline cold block after an unconditional terminator.
            } else {
                continue;
            }
            for (s..i + 1) |k| {
                if (!live[k].dead) moved[k] = true;
            }
            try ranges.append(scratch, .{ .start = s, .end = i });
        }
        if (ranges.items.len == 0) break;

        live = applyColdOutline(live, moved, ranges.items, reordered, old_to_new, landing_calls, landing_pads, tables);
        outlined.* = true;
    }
    return live;
}

fn hasVex256(items: []const Inst) bool {
    for (items) |it| {
        if (it.dead or it.kind != .normal) continue;
        if ((it.len >= 3 and it.bytes[0] == 0xc4 and (it.bytes[2] & 4) != 0) or
            (it.len >= 2 and it.bytes[0] == 0xc5 and (it.bytes[1] & 4) != 0) or
            (it.len >= 4 and it.bytes[0] == 0x62 and (it.bytes[3] & 0x60) != 0))
        {
            return true;
        }
    }
    return false;
}

fn hasEvex512(items: []const Inst) bool {
    for (items) |it| {
        if (it.dead or it.kind != .normal) continue;
        if (it.len >= 4 and it.bytes[0] == 0x62 and (it.bytes[3] & 0x60) == 0x40) return true;
    }
    return false;
}

fn instructionPass(
    items: []Inst,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
    cpu: CpuFeatures,
    rounding: Rounding,
) void {
    recomputeIncoming(items, landing_pads, tables, incoming);
    const has_ymm256 = hasVex256(items);
    const has_zmm512 = hasEvex512(items);
    for (items, 0..) |*it, i| {
        if (it.dead or it.kind != .normal or it.ref_idx != NONE) continue;
        // Identity move: `mov r64, r64`, `movaps xmm, xmm`, `movdqa xmm, xmm`, `vmovdqa ymm, ymm`.
        // Preserve VEX.128, sub-512 EVEX, and (when 512-bit EVEX is present) VEX.256 self-moves:
        // each zeroes the upper lanes of YMM/ZMM registers.
        const vex_clears_upper = (it.bytes[0] == 0xc4 and it.len >= 3 and (has_zmm512 or (it.bytes[2] & 4) == 0)) or
            (it.bytes[0] == 0xc5 and it.len >= 2 and (has_zmm512 or (it.bytes[1] & 4) == 0)) or
            (it.bytes[0] == 0x62 and it.len >= 4 and (it.bytes[3] & 0x60) != 0x40);
        if (!it.pinned and
            !vex_clears_upper and
            it.step.kind == .move and
            it.step.rd == it.step.a and
            (it.step.rd >= FP or it.step.width == 8))
        {
            const next = nextLive(items, i);
            if (next < items.len) {
                killAndRedirect(items, landing_pads, tables, incoming, i, next);
                continue;
            }
        }
        if (foldCmpZero(it)) continue;
        if (foldTestAllOnes(it)) continue;

        const next = nextLive(items, i);
        if (next >= items.len or incoming[next] != 0 or items[next].pinned or items[next].ref_idx != NONE) continue;

        // Scalar FMA3 contraction (`(v)mulsd/ss` + `(v)addsd/ss` or `(v)subsd/ss`).
        if (cpu.fma and rounding == .contract and !it.pinned) {
            if (matchScalarFp(it)) |mul| {
                if (mul.op == 0x59) {
                    if (matchScalarFp(&items[next])) |add| {
                        if (add.double == mul.double and (add.op == 0x58 or add.op == 0x5c)) {
                            const t = mul.dst;
                            const t_is_lhs = add.lhs == t;
                            const t_is_rhs = add.rhs == t;
                            const d = add.dst;
                            // Scalar FMA3 preserves bits 64..127 of `d` (require identical provenance) and zeroes
                            // bits 128..255; legacy SSE `add` preserves bits 128..255, so block contraction if any
                            // 256-bit VEX instruction exists in the function unless `items[next]` is already VEX.
                            const orig_upper: u4 = if (t_is_lhs) mul.lhs else add.lhs;
                            const next_b0 = items[next].bytes[0];
                            const mul_b0 = it.bytes[0];
                            const upper_ymm_safe = next_b0 == 0xc4 or next_b0 == 0xc5 or !has_ymm256;
                            const need_full_ymm = has_ymm256 and (mul_b0 == 0xc4 or mul_b0 == 0xc5);
                            if (t_is_lhs != t_is_rhs and
                                orig_upper == d and
                                upper_ymm_safe and
                                (d == t or xmmDead(items, incoming, nextLive(items, next), t, need_full_ymm)))
                            {
                                const c = if (t_is_lhs) add.rhs else add.lhs;
                                const is_sub = add.op == 0x5c;
                                const sub_prod = is_sub and t_is_rhs;
                                const sub_addend = is_sub and t_is_lhs;
                                if (d == c) {
                                    // d = ±(a * b) ± d  =>  vfmadd231 / vfmsub231 / vfnmadd231 d, a, b
                                    writeVexFma(
                                        &items[next],
                                        mul.double,
                                        if (sub_prod) 0xbd else if (sub_addend) 0xbb else 0xb9,
                                        d,
                                        mul.lhs,
                                        mul.rhs,
                                    );
                                    killAndRedirect(items, landing_pads, tables, incoming, i, next);
                                    continue;
                                } else if (d == mul.lhs or d == mul.rhs) {
                                    // d = ±(d * other) ± c  =>  vfmadd213 / vfmsub213 / vfnmadd213 d, other, c
                                    const other = if (d == mul.lhs) mul.rhs else mul.lhs;
                                    writeVexFma(
                                        &items[next],
                                        mul.double,
                                        if (sub_prod) 0xad else if (sub_addend) 0xab else 0xa9,
                                        d,
                                        other,
                                        c,
                                    );
                                    killAndRedirect(items, landing_pads, tables, incoming, i, next);
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

const rsp_table_cap: u32 = 16;
const rsp_window_insts: u32 = 64;

const RspValue = union(enum) {
    reg: u4,
    imm32: i32,
};

const RspSlot = struct {
    disp: i64,
    val: RspValue,
    step: u32,
};

const PendingRspStore = struct {
    disp: i64,
    idx: u32,
};

const RspTable = struct {
    entries: [rsp_table_cap]RspSlot = undefined,
    len: u32 = 0,
    pending: [rsp_table_cap]PendingRspStore = undefined,
    pending_len: u32 = 0,

    fn reset(self: *RspTable) void {
        self.len = 0;
        self.pending_len = 0;
    }

    fn clearPending(self: *RspTable) void {
        self.pending_len = 0;
    }

    fn slotsOverlap(a: i64, b: i64) bool {
        const diff: i128 = @as(i128, a) - @as(i128, b);
        return diff > -8 and diff < 8;
    }

    fn readPending(self: *RspTable, disp: i64) void {
        assert(self.pending_len <= rsp_table_cap);
        var i: usize = 0;
        while (i < self.pending_len) {
            if (slotsOverlap(self.pending[i].disp, disp)) {
                self.pending_len -= 1;
                self.pending[i] = self.pending[self.pending_len];
            } else {
                i += 1;
            }
        }
    }

    /// Eliminates an unread straight-line `[rsp + disp]` 64-bit store overwritten at the exact same
    /// displacement, and tracks the new store when it is unpinned.
    fn recordPendingStore(
        self: *RspTable,
        items: []Inst,
        landing_pads: []u32,
        tables: []DecodedTable,
        incoming: []u32,
        disp: i64,
        idx: u32,
    ) void {
        assert(self.pending_len <= rsp_table_cap);
        var i: usize = 0;
        while (i < self.pending_len) {
            const e = self.pending[i];
            if (e.disp == disp) {
                assert(!items[e.idx].dead);
                assert(!items[e.idx].pinned);
                killAndRedirect(items, landing_pads, tables, incoming, e.idx, nextLive(items, e.idx));
                self.pending_len -= 1;
                self.pending[i] = self.pending[self.pending_len];
            } else if (slotsOverlap(e.disp, disp)) {
                self.pending_len -= 1;
                self.pending[i] = self.pending[self.pending_len];
            } else {
                i += 1;
            }
        }
        if (items[idx].pinned) return;
        if (self.pending_len == rsp_table_cap) {
            var oldest: usize = 0;
            for (1..self.pending_len) |k| {
                if (self.pending[k].idx < self.pending[oldest].idx) oldest = k;
            }
            self.pending[oldest] = .{ .disp = disp, .idx = idx };
        } else {
            self.pending[self.pending_len] = .{ .disp = disp, .idx = idx };
            self.pending_len += 1;
        }
        assert(self.pending_len <= rsp_table_cap);
    }

    fn killReg(self: *RspTable, reg: u4) void {
        assert(self.len <= rsp_table_cap);
        assert(reg != 4);
        var i: usize = 0;
        while (i < self.len) {
            if (self.entries[i].val == .reg and self.entries[i].val.reg == reg) {
                self.len -= 1;
                self.entries[i] = self.entries[self.len];
            } else {
                i += 1;
            }
        }
    }

    fn lookup(self: *const RspTable, disp: i64, live_step: u32) ?RspValue {
        assert(self.len <= rsp_table_cap);
        for (self.entries[0..self.len]) |e| {
            assert(live_step >= e.step);
            if (e.disp == disp and live_step - e.step <= rsp_window_insts) return e.val;
        }
        return null;
    }

    fn record(self: *RspTable, disp: i64, val: RspValue, live_step: u32) void {
        assert(self.len <= rsp_table_cap);
        if (val == .reg) assert(val.reg != 4);
        var i: usize = 0;
        while (i < self.len) {
            assert(live_step >= self.entries[i].step);
            if (slotsOverlap(self.entries[i].disp, disp) or live_step - self.entries[i].step > rsp_window_insts) {
                self.len -= 1;
                self.entries[i] = self.entries[self.len];
            } else {
                i += 1;
            }
        }
        if (self.len == rsp_table_cap) {
            var oldest: usize = 0;
            for (1..self.len) |k| {
                if (self.entries[k].step < self.entries[oldest].step) oldest = k;
            }
            self.entries[oldest] = .{ .disp = disp, .val = val, .step = live_step };
        } else {
            self.entries[self.len] = .{ .disp = disp, .val = val, .step = live_step };
            self.len += 1;
        }
        assert(self.len <= rsp_table_cap);
    }
};

/// True for `[REX] lfence/mfence/sfence` (`[4x] 0f ae e8/f0/f8`) and `pause` (`f3 90`),
/// which decode as `.nop` but act as memory or spin-loop barriers.
fn isMemorySync(it: *const Inst) bool {
    if (it.kind != .normal or it.len < 2) return false;
    if (it.len == 2 and it.bytes[0] == 0xf3 and it.bytes[1] == 0x90) return true;
    var at: usize = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) at = 1;
    return at + 1 < it.len and it.bytes[at] == 0x0f and it.bytes[at + 1] == 0xae;
}

/// True when `sp_add_idx` (`add rsp, imm > 0`) is followed solely by callee-saved `pop`s or pure
/// register moves/immediates (never reading the released frame) and terminates in `ret`.
fn isEpilogueAfterSpAdd(items: []const Inst, incoming: []const u32, sp_add_idx: usize) bool {
    var k = nextLive(items, sp_add_idx);
    var steps: usize = 0;
    while (k < items.len and steps < 16) : (k = nextLive(items, k)) {
        steps += 1;
        if (incoming[k] != 0) return false;
        const it = &items[k];
        if (it.kind != .normal or isBreakpoint(it)) return false;
        const s = it.step;
        switch (s.kind) {
            .ret => return true,
            .pop => if (s.base != NO or s.rd == SP or s.rd == 4) return false,
            .move, .imm => if (s.base != NO or s.a == SP or s.a == 4 or s.rd == SP or s.rd == 4) return false,
            else => return false,
        }
    }
    return false;
}

const max_rsp_snapshots: usize = 256;

const SavedRsp = struct {
    entries: [rsp_table_cap]RspSlot,
    len: u32,
};

/// Multi-slot straight-line `[rsp + disp]` 64-bit store-to-load forwarding, load-to-load forwarding,
/// ALU/CMP stack-operand forwarding, overwritten dead-store elimination, dead return-slot store
/// elimination before epilogue `add rsp, frame; ret`, and single-predecessor forward propagation
/// across `jcc`/`jmp` edges.
/// Conditional jumps (`jcc`) clear pending dead-store candidates (taken targets may read `[rsp+disp]`)
/// while keeping tracked slot values alive along unmerged fallthrough paths; any merge point,
/// non-plain-RSP memory store, SP update, fence, call, or non-`jcc` boundary resets all tracked slots.
fn rspStoreForwardPass(
    scratch: Allocator,
    items: []Inst,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
) Allocator.Error!void {
    recomputeIncoming(items, landing_pads, tables, incoming);
    const entry = firstLive(items);
    const pred_idx = try scratch.alloc(u32, items.len);
    @memset(pred_idx, NONE);
    var saved: ArrayListUnmanaged(SavedRsp) = .empty;
    var table: RspTable = .{};
    var live_step: u32 = 0;
    for (items, 0..) |*it, i| {
        if (it.dead) continue;
        live_step += 1;
        if (incoming[i] != 0) {
            const no_fallthrough = if (prevLive(items, i)) |p| isUnconditionalTerm(&items[p]) else true;
            if (i != entry and incoming[i] == 1 and no_fallthrough and pred_idx[i] != NONE) {
                const snap = saved.items[pred_idx[i]];
                @memcpy(table.entries[0..snap.len], snap.entries[0..snap.len]);
                table.len = snap.len;
                table.pending_len = 0;
            } else {
                table.reset();
            }
        }
        if (it.kind == .jcc) {
            if (table.len != 0 and
                it.target_idx > i and
                it.target_idx < items.len and
                incoming[it.target_idx] == 1 and
                pred_idx[it.target_idx] == NONE and
                saved.items.len < max_rsp_snapshots)
            {
                pred_idx[it.target_idx] = @intCast(saved.items.len);
                try saved.append(scratch, .{ .entries = table.entries, .len = table.len });
            }
            // Taken target may read `[rsp+disp]`, so prior stores are no longer dead-store
            // candidates; fallthrough preserves all registers, memory, and `rsp`.
            table.clearPending();
            continue;
        }
        if (it.kind == .jmp and it.ref_idx == NONE) {
            if (table.len != 0 and
                it.target_idx > i and
                it.target_idx < items.len and
                incoming[it.target_idx] == 1 and
                pred_idx[it.target_idx] == NONE and
                saved.items.len < max_rsp_snapshots)
            {
                pred_idx[it.target_idx] = @intCast(saved.items.len);
                try saved.append(scratch, .{ .entries = table.entries, .len = table.len });
            }
            table.reset();
            continue;
        }
        if (it.kind != .normal or isBlockBoundary(it) or isMemorySync(it)) {
            table.reset();
            continue;
        }
        if (isPlainRspStore64(it)) {
            const src: u4 = @intCast(it.step.a);
            if (!it.pinned) {
                if (table.lookup(it.step.disp, live_step)) |val| {
                    if (val == .reg and val.reg == src) {
                        const next = nextLive(items, i);
                        if (next < items.len) {
                            killAndRedirect(items, landing_pads, tables, incoming, i, next);
                            continue;
                        }
                    }
                }
            }
            table.recordPendingStore(items, landing_pads, tables, incoming, it.step.disp, @intCast(i));
            table.record(it.step.disp, .{ .reg = src }, live_step);
            continue;
        }
        if (matchPlainRspStoreImm64(it)) |imm| {
            if (!it.pinned) {
                if (table.lookup(it.step.disp, live_step)) |val| {
                    if (val == .imm32 and val.imm32 == imm) {
                        const next = nextLive(items, i);
                        if (next < items.len) {
                            killAndRedirect(items, landing_pads, tables, incoming, i, next);
                            continue;
                        }
                    }
                }
            }
            table.recordPendingStore(items, landing_pads, tables, incoming, it.step.disp, @intCast(i));
            table.record(it.step.disp, .{ .imm32 = imm }, live_step);
            continue;
        }
        if (isPlainRspLoad64(it)) {
            const dst: u4 = @intCast(it.step.rd);
            if (!it.pinned) {
                if (table.lookup(it.step.disp, live_step)) |val| {
                    switch (val) {
                        .reg => |src| {
                            const next = nextLive(items, i);
                            if (dst == src) {
                                if (next < items.len) {
                                    killAndRedirect(items, landing_pads, tables, incoming, i, next);
                                    continue;
                                }
                            } else {
                                // If the very next live load reads a tracked slot held in `dst`, emit
                                // that move first so `dst <- src` does not clobber it and stall.
                                if (next < items.len and
                                    incoming[next] == 0 and
                                    !items[next].pinned and
                                    isPlainRspLoad64(&items[next]))
                                {
                                    const dst2: u4 = @intCast(items[next].step.rd);
                                    if (dst2 != dst and dst2 != src) {
                                        const disp2 = items[next].step.disp;
                                        if (table.lookup(disp2, live_step + 1)) |val2| {
                                            if (val2 == .reg and val2.reg == dst) {
                                                writeMov64(it, dst2, dst);
                                                writeMov64(&items[next], dst, src);
                                                table.killReg(dst2);
                                                table.killReg(dst);
                                                table.record(disp2, .{ .reg = dst2 }, live_step);
                                                continue;
                                            }
                                        }
                                    }
                                }
                                writeMov64(it, dst, src);
                                table.killReg(dst);
                                continue;
                            }
                        },
                        .imm32 => |imm| {
                            writeMovImm32(it, dst, imm);
                            table.killReg(dst);
                            continue;
                        },
                    }
                }
            }
            table.readPending(it.step.disp);
            table.killReg(dst);
            table.record(it.step.disp, .{ .reg = dst }, live_step);
            continue;
        }
        if (isPlainRspAlu64(it)) {
            const dst: u4 = @intCast(it.step.rd);
            if (!it.pinned) {
                if (table.lookup(it.step.disp, live_step)) |val| {
                    if (val == .reg) {
                        writeAluReg64(it, it.bytes[1] - 2, dst, val.reg);
                        table.killReg(dst);
                        continue;
                    }
                }
            }
            table.readPending(it.step.disp);
            table.killReg(dst);
            continue;
        }
        if (isPlainRspCmp64(it)) {
            const reg: u4 = @intCast(it.step.c);
            assert(reg != 4);
            if (!it.pinned) {
                if (table.lookup(it.step.disp, live_step)) |val| {
                    if (val == .reg) {
                        assert(val.reg != 4);
                        if (it.bytes[1] == 0x39) {
                            writeAluReg64(it, 0x39, val.reg, reg);
                        } else {
                            writeAluReg64(it, 0x39, reg, val.reg);
                        }
                        continue;
                    }
                }
            }
            table.readPending(it.step.disp);
            continue;
        }
        if (it.step.kind == .sp_set and
            it.step.a == SP and
            it.step.rd == NO and
            it.step.disp > 0 and
            table.pending_len != 0 and
            isEpilogueAfterSpAdd(items, incoming, i))
        {
            for (table.pending[0..table.pending_len]) |e| {
                if (e.disp >= 0 and e.disp + 8 <= it.step.disp and !items[e.idx].dead and !items[e.idx].pinned) {
                    killAndRedirect(items, landing_pads, tables, incoming, e.idx, nextLive(items, e.idx));
                }
            }
            table.reset();
            continue;
        }
        if (it.step.kind == .load or it.step.base != NO) table.clearPending();
        switch (it.step.kind) {
            // Any store not matched by `isPlainRspStore64` (non-RSP, SIB, partial width, imm, xchg,
            // lock RMW, vector), any RSP update, or any call/syscall invalidates all tracked slots.
            .store, .push, .pop, .sp_set, .sp_align, .call, .call_reg, .syscall => {
                table.reset();
                continue;
            },
            else => {},
        }
        for ([_]u8{ it.step.rd, it.step.rd2 }) |w| {
            // Instructions like `bts rsp, imm`, `cvttsd2si rsp, xmm`, or `mov rsp, imm64`
            // write SP (253 or raw 4) directly as `.op`/`.imm`, shifting all `[rsp+disp]` slots.
            if (w == SP or w == 4) {
                table.reset();
                break;
            }
            if (w < 16) table.killReg(@intCast(w));
        }
    }
}

/// Returns the exclusive index past a valid epilogue tail starting after `idx` (`add rsp, >= spill_end`
/// or `mov rsp, rbp`), or `null` if any instruction before `ret`/tail-jump can read frame memory or
/// branch back into the function.
fn epilogueTailEnd(items: []const Inst, idx: usize) ?usize {
    var k = nextLive(items, idx);
    var steps: usize = 0;
    while (k < items.len and steps < 20) : (k = nextLive(items, k)) {
        steps += 1;
        const it = &items[k];
        if (it.kind == .jmp and it.ref_idx != NONE) return k + 1;
        if (it.kind != .normal or isBreakpoint(it)) return null;
        const s = it.step;
        switch (s.kind) {
            .ret, .jump_reg => return k + 1,
            .jump => return if (it.ref_idx != NONE) k + 1 else null,
            .vzeroupper => {},
            .pop => if (s.base != NO or s.rd == SP or s.rd == 4) return null,
            .move, .imm => if (s.base != NO or s.a == SP or s.a == 4 or s.rd == SP or s.rd == 4) return null,
            else => return null,
        }
    }
    return null;
}

const max_dead_spill_bytes: u32 = 1 << 20;

fn isLea64(it: *const Inst) bool {
    return it.kind == .normal and
        it.ref_idx == NONE and
        it.len >= 3 and
        (it.bytes[0] & 0xf8) == 0x48 and
        it.bytes[1] == 0x8d;
}

/// True when `lea dst, [rsp + spill_start]` at `idx` is only compared (e.g. a one-past-the-end
/// `stack_alloc` pointer check `lea end, [rsp+start]; cmp base, end; mov end, ...`) and overwritten
/// in the same basic block before `dst` can ever be dereferenced, copied, or passed to a call.
fn isNonEscapingEndPtrCmp(items: []const Inst, incoming: []const u32, idx: usize, dst: u8) bool {
    if (dst >= 16 or dst == 4) return false;
    var k = nextLive(items, idx);
    var steps: usize = 0;
    while (k < items.len and steps < 8) : (k = nextLive(items, k)) {
        steps += 1;
        if (incoming[k] != 0) return false;
        const it = &items[k];
        if (it.kind != .normal) return false;
        const s = it.step;
        if (s.base == dst or s.index == dst) return false;
        if (s.kind == .store and s.a == dst) return false;
        if (s.kind == .call or s.kind == .call_reg or s.kind == .syscall or s.kind == .ret or s.kind == .trap) {
            return false;
        }
        const reads_dst = s.a == dst or s.b == dst or s.c == dst;
        if (s.rd == dst or s.rd2 == dst) {
            // Clean overwrite without reading `dst` (e.g. `mov eax, 0` or `xor eax, eax` after `cmp`).
            if (!reads_dst or (s.kind == .imm and s.imm == 0)) return true;
            return false;
        }
        // Only allow pure comparison reads (`cmp` has `rd == NO`, `base == NO`, `flags_out`).
        if (reads_dst and (s.kind != .op or s.rd != NO or s.base != NO or !s.flags_out)) return false;
    }
    return false;
}

/// Whole-function dead spill-store elimination over the compiler-owned private spill range
/// `[spill_start, spill_end)`. After `rspStoreForwardPass` forwards loads into registers, a spill
/// store whose 8-byte slot is never read anywhere in the function (including across loop back-edges)
/// can be deleted, exposing dead register moves to `deadMovePass`.
fn deadSpillStorePass(
    scratch: Allocator,
    items: []Inst,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
    spill_start: u32,
    spill_end: u32,
) Allocator.Error!void {
    if (spill_start >= spill_end) return;
    const range = spill_end - spill_start;
    if (range > max_dead_spill_bytes or (spill_start & 7) != 0 or (spill_end & 7) != 0) return;
    const slot_count: usize = @intCast(range / 8);
    assert(slot_count > 0);
    const slot_read = try scratch.alloc(bool, slot_count);
    @memset(slot_read, false);
    recomputeIncoming(items, landing_pads, tables, incoming);

    const start_i64: i64 = spill_start;
    const end_i64: i64 = spill_end;
    var saw_spill = false;
    var saw_rbp_from_sp = false;
    var has_candidate = false;
    var epilogue_until: usize = 0;

    for (items, 0..) |*it, i| {
        if (it.dead) continue;
        if (it.kind == .opaque_run) return;
        const s = it.step;

        if (s.kind == .sp_set) {
            if (s.a == SP and s.disp <= 0) {
                if (saw_spill) return;
                continue;
            }
            if (s.a == SP and s.disp < end_i64) return;
            const tail_end = epilogueTailEnd(items, i) orelse return;
            if (tail_end > epilogue_until) epilogue_until = tail_end;
            continue;
        }
        if (s.kind == .sp_align or s.kind == .push) {
            if (saw_spill) return;
            continue;
        }
        if (s.kind == .pop) {
            if (i >= epilogue_until) return;
            continue;
        }
        if (s.rd == SP or s.rd == 4 or s.rd2 == SP or s.rd2 == 4) return;
        if (s.kind == .move and s.rd == 5 and s.a == SP and s.base == NO and s.index == NO) {
            saw_rbp_from_sp = true;
            continue;
        }
        // Reject `[rbp + disp]` below incoming stack arguments when `rbp` was set from `rsp`,
        // since negative/low RBP offsets can alias frame slots relative to `rsp`.
        if (saw_rbp_from_sp and s.base == 5 and s.disp < 16) return;

        if (isPlainRspStore64(it) or matchPlainRspStoreImm64(it) != null) {
            const disp = s.disp;
            if (disp >= start_i64 and disp + 8 <= end_i64 and ((disp - start_i64) & 7) == 0) {
                saw_spill = true;
                if (!it.pinned) has_candidate = true;
                continue;
            }
            if (disp < end_i64 and disp + 8 > start_i64) return;
            continue;
        }

        // `lea r64, [rsp + disp]` decodes to `.add` (`s.a == SP, s.b == NO`); indexed `lea` decodes to `.op` (`s.a ==
        // SP, s.b != NO`).
        if (isLea64(it) and s.a == SP and s.base == NO and s.index == NO) {
            if (s.kind == .add and s.b == NO) {
                if (s.disp == start_i64 and isNonEscapingEndPtrCmp(items, incoming, i, s.rd)) continue;
                if (s.disp >= start_i64 and s.disp < end_i64) return;
                continue;
            }
            if (s.kind == .op and s.b != NO) {
                if (s.disp >= start_i64) return;
                continue;
            }
            return;
        }

        if (s.base == SP) {
            if (s.index != NO) {
                if (s.disp >= start_i64) return;
                continue;
            }
            const width: i64 = @max(@as(i64, 1), s.width);
            const lo = s.disp;
            const hi = lo + width;
            if (lo < end_i64 and hi > start_i64) {
                saw_spill = true;
                const first: usize = @intCast(@divFloor(@max(lo, start_i64) - start_i64, 8));
                const last: usize = @intCast(@divFloor(@min(hi, end_i64) - 1 - start_i64, 8));
                for (first..last + 1) |slot| slot_read[slot] = true;
            }
            continue;
        }

        if (s.index == SP or s.a == SP or s.b == SP or s.c == SP) return;
    }

    if (!has_candidate) return;
    for (items, 0..) |*it, i| {
        if (it.dead or it.pinned) continue;
        if (!isPlainRspStore64(it) and matchPlainRspStoreImm64(it) == null) continue;
        const disp = it.step.disp;
        if (disp < start_i64 or disp + 8 > end_i64 or ((disp - start_i64) & 7) != 0) continue;
        const slot: usize = @intCast(@divExact(disp - start_i64, 8));
        if (slot_read[slot]) continue;
        const next = nextLive(items, i);
        if (next < items.len) killAndRedirect(items, landing_pads, tables, incoming, i, next);
    }
}

const FlagKind = enum { all_logic, zsf_pf, zsf_only, zf_only, unsigned_eq };

const ActiveTest = struct {
    reg: u4,
    width32: bool,
    zero_ext64: bool,
    is_zero: bool,
    flags: FlagKind,
};

fn matchTestSelf(it: *const Inst) ?struct { reg: u4, width32: bool } {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 2 or it.len > 3) return null;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        at = 1;
    }
    if (at + 2 != it.len or (rex & 2) != 0) return null;
    if (it.bytes[at] != 0x85 or (it.bytes[at + 1] >> 6) != 3) return null;
    const reg: u4 = @intCast(((it.bytes[at + 1] >> 3) & 7) | ((rex >> 2 & 1) << 3));
    const rm: u4 = @intCast((it.bytes[at + 1] & 7) | ((rex & 1) << 3));
    if (reg != rm or reg == 4) return null;
    return .{ .reg = reg, .width32 = (rex & 8) == 0 };
}

fn matchVexFlagAlu(it: *const Inst) ?ActiveTest {
    if (it.len < 5 or it.bytes[0] != 0xc4) return null;
    const b1 = it.bytes[1];
    const b2 = it.bytes[2];
    const op = it.bytes[3];
    const modrm = it.bytes[4];
    // VEX.LZ.0F38.W0/W1 (pp == 0): `andn` (F2), `blsr`/`blsmsk`/`blsi` (F3 /1..3), `bzhi` (F5), reg or mem.
    if ((b1 & 0x1f) != 2 or (b2 & 0x07) != 0) return null;
    if ((modrm >> 6) == 3) {
        if (it.len != 5) return null;
    } else if (it.step.kind != .load or it.step.mem_arith != .bmi_mem) {
        return null;
    }
    const width32 = (b2 & 0x80) == 0;
    if (op == 0xf2 or op == 0xf5) {
        const dst: u4 = @intCast(((modrm >> 3) & 7) | ((~b1 >> 7 & 1) << 3));
        if (dst == 4) return null;
        return .{ .reg = dst, .width32 = width32, .zero_ext64 = width32, .is_zero = false, .flags = .zsf_only };
    }
    if (op == 0xf3) {
        const r_bit = (~b1 >> 7) & 1;
        const ext = (modrm >> 3) & 7;
        if (r_bit != 0 or (ext != 1 and ext != 2 and ext != 3)) return null;
        const dst: u4 = @intCast((~b2 >> 3) & 0xf);
        if (dst == 4) return null;
        return .{ .reg = dst, .width32 = width32, .zero_ext64 = width32, .is_zero = false, .flags = .zsf_only };
    }
    return null;
}

/// Matches 32/64-bit flag-setting `add`/`adc`/`sub`/`sbb`/`and`/`or`/`xor`/`neg`, non-zero immediate
/// `shl`/`shr`/`sar`, and BMI1/BMI2 `andn`/`blsr`/`blsmsk`/`blsi`/`bzhi` writing a GPR (`reg != RSP`).
/// Excludes `lea`, `mov`, `imul`, variable shifts, rotates, memory destinations, and 8/16-bit ops.
fn matchFlagAlu(it: *const Inst) ?ActiveTest {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 2) return null;
    if (it.bytes[0] == 0xc4) return matchVexFlagAlu(it);
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        at = 1;
        if (at + 1 >= it.len) return null;
    }
    const width32 = (rex & 8) == 0;
    const op = it.bytes[at];
    const modrm = it.bytes[at + 1];
    const mod = modrm >> 6;
    const reg: u4 = @intCast(((modrm >> 3) & 7) | ((rex >> 2 & 1) << 3));
    const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
    const ext = (modrm >> 3) & 7;
    return switch (op) {
        0x01, 0x11, 0x19, 0x29 => if (mod == 3 and at + 2 == it.len and (rex & 2) == 0 and rm != 4)
            .{ .reg = rm, .width32 = width32, .zero_ext64 = width32, .is_zero = false, .flags = .zsf_pf }
        else
            null,
        0x21, 0x09, 0x31 => if (mod == 3 and at + 2 == it.len and (rex & 2) == 0 and rm != 4)
            .{
                .reg = rm,
                .width32 = width32,
                .zero_ext64 = width32,
                .is_zero = op == 0x31 and reg == rm,
                .flags = .all_logic,
            }
        else
            null,
        0x03, 0x2b => if (!width32 and reg != 4)
            .{ .reg = reg, .width32 = false, .zero_ext64 = false, .is_zero = false, .flags = .zsf_pf }
        else
            null,
        0x23, 0x0b, 0x33 => if (!width32 and reg != 4)
            .{ .reg = reg, .width32 = false, .zero_ext64 = false, .is_zero = false, .flags = .all_logic }
        else
            null,
        0x80, 0x81, 0x83 => blk: {
            const want_len: usize = if (op == 0x83) at + 3 else at + 6;
            if (mod != 3 or it.len != want_len or (rex & 6) != 0 or rm == 4) break :blk null;
            const fk: FlagKind = switch (ext) {
                0, 2, 3, 5 => .zsf_pf,
                1, 4, 6 => .all_logic,
                else => break :blk null,
            };
            break :blk .{ .reg = rm, .width32 = width32, .zero_ext64 = width32, .is_zero = false, .flags = fk };
        },
        0xc1 => blk: {
            if (mod != 3 or at + 3 != it.len or (rex & 6) != 0 or rm == 4) break :blk null;
            if (ext != 4 and ext != 5 and ext != 7) break :blk null;
            const mask: u8 = if (width32) 31 else 63;
            if ((it.bytes[at + 2] & mask) == 0) break :blk null;
            break :blk .{ .reg = rm, .width32 = width32, .zero_ext64 = width32, .is_zero = false, .flags = .zsf_pf };
        },
        0xf7 => if (mod == 3 and at + 2 == it.len and (rex & 6) == 0 and ext == 3 and rm != 4)
            .{ .reg = rm, .width32 = width32, .zero_ext64 = width32, .is_zero = false, .flags = .zsf_pf }
        else
            null,
        else => null,
    };
}

/// True for any instruction that may alter EFLAGS, including `flags_clobber` ops
/// (shifts, multiplies, divides) and `add/sub/and rsp, imm` (`.sp_set`/`.sp_align`).
fn modifiesFlags(it: *const Inst) bool {
    if (it.kind == .opaque_run or it.step.flags_out or it.step.flags_clobber) return true;
    return switch (it.step.kind) {
        .call, .call_reg, .syscall, .sp_set, .sp_align => true,
        else => false,
    };
}

fn ccMatchesFlagKind(cc: u4, flags: FlagKind) bool {
    return switch (flags) {
        .all_logic => true,
        .zsf_pf => switch (cc) {
            0x4, 0x5, 0x8, 0x9, 0xa, 0xb => true, // e, ne, s, ns, p, np
            else => false,
        },
        .zsf_only => switch (cc) {
            0x4, 0x5, 0x8, 0x9 => true, // e, ne, s, ns (BMI1/BMI2 leave PF undefined)
            else => false,
        },
        .zf_only => cc == 0x4 or cc == 0x5, // e, ne (32-bit zero-extending write feeding 64-bit test)
        .unsigned_eq => cc >= 0x2 and cc <= 0x7, // b, ae, e, ne, be, a (CF/ZF only; excludes SF/OF/PF)
    };
}

fn activeTestFlags(prev: ActiveTest, cur_width32: bool) ?FlagKind {
    if (prev.width32 == cur_width32) return prev.flags;
    if (prev.width32 and !cur_width32) {
        if (prev.is_zero) return .all_logic;
        return if (prev.zero_ext64) .zf_only else null;
    }
    return null;
}

/// Returns the x86 condition code (0..15) for `cmovcc`/`setcc`, or `null` for any other flag consumer.
fn normalFlagConsumerCc(it: *const Inst) ?u4 {
    if (it.kind != .normal or it.len < 3) return null;
    var at: usize = 0;
    if ((it.bytes[at] & 0xf0) == 0x40) {
        at += 1;
        if (at + 2 >= it.len) return null;
    }
    if (it.bytes[at] != 0x0f) return null;
    const op2 = it.bytes[at + 1];
    if ((op2 >= 0x40 and op2 <= 0x4f) or (op2 >= 0x90 and op2 <= 0x9f)) {
        return @intCast(op2 & 0xf);
    }
    return null;
}

/// True when `it` never reads EFLAGS and unconditionally overwrites or discards all five status flags.
fn isDeadFlagSink(it: *const Inst) bool {
    if (isTrapInst(it)) return true;
    if (it.kind == .jmp and it.ref_idx != NONE) return true;
    if (it.kind != .normal or it.step.flags_in) return false;
    return switch (it.step.kind) {
        .ret, .trap, .call, .call_reg => true,
        .jump => it.ref_idx != NONE,
        else => clobbersAllStatusFlags(it),
    };
}

const flag_scan_work_max: u32 = 8;
const flag_scan_steps_max: u32 = 32;

/// Bounded proof that every reachable flag consumer starting at `start` (before all five status
/// flags are overwritten or the function returns/calls/traps) reads only flags matching the
/// preceding ALU/test op (`all_logic`, `zsf_pf`, `zsf_only`, or `zf_only`).
fn flagConsumersSafe(items: []const Inst, start: usize, flags: FlagKind) bool {
    var work: [flag_scan_work_max]usize = undefined;
    var work_len: u32 = 1;
    work[0] = start;
    var steps: u32 = 0;
    while (work_len > 0) {
        work_len -= 1;
        var i = work[work_len];
        while (true) {
            // Terminates because every visited live instruction increments `steps` up to `flag_scan_steps_max`.
            if (i >= items.len) return false;
            if (items[i].dead) {
                i += 1;
                continue;
            }
            if (steps >= flag_scan_steps_max) return false;
            steps += 1;
            const it = &items[i];
            if (isBreakpoint(it)) return false;
            if (isTrapInst(it)) break;
            switch (it.kind) {
                .opaque_run => return false,
                .jmp => {
                    if (it.ref_idx != NONE) break; // tail call clobbers flags
                    if (it.target_idx >= items.len) return false;
                    i = it.target_idx;
                    continue;
                },
                .jcc => {
                    if (!ccMatchesFlagKind(it.cc, flags)) return false;
                    if (it.target_idx >= items.len or work_len >= flag_scan_work_max) return false;
                    work[work_len] = it.target_idx;
                    work_len += 1;
                    i += 1;
                    continue;
                },
                .normal => {},
            }
            if (it.step.flags_in) {
                const cc = normalFlagConsumerCc(it) orelse return false;
                if (!ccMatchesFlagKind(cc, flags)) return false;
            }
            switch (it.step.kind) {
                .ret, .trap, .call, .call_reg => break,
                .cond, .jump_reg, .syscall => return false,
                .jump => if (it.ref_idx != NONE) break else return false,
                else => if (clobbersAllStatusFlags(it)) break,
            }
            i += 1;
        }
    }
    return true;
}

/// Bounded CFG proof that GPR `r` is overwritten before any read (or dead at `ret`/`ud2`) on every
/// path starting at `start`.
fn gprDeadCfg(items: []const Inst, start: usize, r: u4, win: bool) bool {
    if (r == 4) return false;
    var work: [flag_scan_work_max]usize = undefined;
    var work_len: u32 = 1;
    work[0] = start;
    var steps: u32 = 0;
    while (work_len > 0) {
        work_len -= 1;
        var i = work[work_len];
        while (true) {
            // Terminates because every visited live instruction increments `steps` up to `flag_scan_steps_max`.
            if (i >= items.len) return false;
            if (items[i].dead) {
                i += 1;
                continue;
            }
            if (steps >= flag_scan_steps_max) return false;
            steps += 1;
            const it = &items[i];
            if (isBreakpoint(it)) return false;
            if (isTrapInst(it)) break;
            switch (it.kind) {
                .opaque_run => return false,
                .jmp => {
                    if (it.ref_idx != NONE or it.target_idx >= items.len) return false;
                    i = it.target_idx;
                    continue;
                },
                .jcc => {
                    if (it.target_idx >= items.len or work_len >= flag_scan_work_max) return false;
                    work[work_len] = it.target_idx;
                    work_len += 1;
                    i += 1;
                    continue;
                },
                .normal => {},
            }
            switch (it.step.kind) {
                .ret => if (isVolatileNonReturnGpr(r, win)) break else return false,
                .call, .call_reg, .jump, .jump_reg, .cond, .syscall, .trap => return false,
                else => {},
            }
            if (readsGpr(it, r)) return false;
            if (isFullWriteGpr(it, r)) break;
            i += 1;
        }
    }
    return true;
}

/// Matches 8-bit `setcc r8` writing the low byte of GPR `reg` (`reg != RSP`), excluding legacy `ah`/`ch`/`dh`/`bh`.
fn matchSetccReg8(it: *const Inst) ?struct { reg: u4, cc: u4 } {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 3 or it.len > 4) return null;
    var at: usize = 0;
    var rex: ?u8 = null;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        at = 1;
    }
    if (at + 3 != it.len or it.bytes[at] != 0x0f) return null;
    const op2 = it.bytes[at + 1];
    if (op2 < 0x90 or op2 > 0x9f) return null;
    const modrm = it.bytes[at + 2];
    if ((modrm >> 6) != 3) return null;
    const low = modrm & 7;
    if (rex == null and low >= 4) return null;
    const reg: u4 = @intCast(low | (((rex orelse 0) & 1) << 3));
    if (reg == 4) return null;
    return .{ .reg = reg, .cc = @intCast(op2 & 0xf) };
}

fn rewriteNormalCc(it: *Inst, new_cc: u4) void {
    var at: usize = 0;
    if ((it.bytes[at] & 0xf0) == 0x40) at += 1;
    assert(at + 2 < it.len);
    assert(it.bytes[at] == 0x0f);
    it.bytes[at + 1] = (it.bytes[at + 1] & 0xf0) | @as(u8, new_cc);
}

const CcRewrite = union(enum) {
    swap_cmp,
    setcc_test: u4,

    fn map(self: CcRewrite, cc: u4) ?u4 {
        return switch (self) {
            .swap_cmp => swapCmpCc(cc),
            .setcc_test => |base_cc| switch (cc) {
                0x5 => base_cc, // ne => condition holds
                0x4 => base_cc ^ 1, // e  => condition does not hold
                else => null,
            },
        };
    }
};

/// Proves that every flag consumer starting at `start` (before all status flags are overwritten)
/// is an unpinned `setcc`/`cmovcc`/`jcc` with a mapped condition code and no external entry,
/// and optionally rewrites those condition codes in place.
fn rewriteFlagConsumers(items: []Inst, incoming: []const u32, start: usize, mode: CcRewrite, apply: bool) bool {
    var i = start;
    var steps: usize = 0;
    while (i < items.len and steps < 16) : (i += 1) {
        if (items[i].dead) continue;
        steps += 1;
        const it = &items[i];
        if (isDeadFlagSink(it)) return true;
        if (incoming[i] != 0) return flagsDead(items, i);
        if (isBreakpoint(it) or it.kind == .opaque_run) return false;
        switch (it.kind) {
            .jmp => return it.target_idx < items.len and flagsDead(items, it.target_idx),
            .jcc => {
                if (it.pinned) return false;
                const mapped = mode.map(it.cc) orelse return false;
                if (it.target_idx >= items.len or !flagsDead(items, it.target_idx)) return false;
                if (apply) it.cc = mapped;
                continue;
            },
            .normal => {},
            .opaque_run => unreachable,
        }
        if (it.step.flags_in) {
            if (it.pinned) return false;
            const cc = normalFlagConsumerCc(it) orelse return false;
            const mapped = mode.map(cc) orelse return false;
            if (apply) rewriteNormalCc(it, mapped);
        }
        switch (it.step.kind) {
            .cond, .jump_reg, .syscall => return false,
            .jump => return it.ref_idx != NONE,
            // Partial-flag modifiers (`shl`/`shr`/`sar`/`imul`/`bsf`/`bsr`) leave the original flags unusable,
            // so rewriting remains sound iff no subsequent instruction reads any un-overwritten flag.
            else => if (modifiesFlags(it)) return flagsDead(items, nextLive(items, i)),
        }
    }
    return false;
}

const SetccEntry = struct {
    cc: u4,
    setcc_idx: u32,
    zero_idx: u32,
};

fn killDeadSetcc(
    items: []Inst,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
    entry: SetccEntry,
    r: u4,
    win: bool,
) bool {
    if (entry.setcc_idx == NONE) return false;
    const si: usize = entry.setcc_idx;
    if (items[si].dead or items[si].pinned) return false;
    const s_next = nextLive(items, si);
    if (s_next >= items.len or !gprDeadCfg(items, s_next, r, win)) return false;
    killAndRedirect(items, landing_pads, tables, incoming, si, s_next);
    if (entry.zero_idx != NONE) {
        const zi: usize = entry.zero_idx;
        if (!items[zi].dead and !items[zi].pinned and matchMovZero(&items[zi]) == r) {
            const z_next = nextLive(items, zi);
            if (z_next < items.len and gprDeadCfg(items, z_next, r, win)) {
                killAndRedirect(items, landing_pads, tables, incoming, zi, z_next);
            }
        }
    }
    return true;
}

/// Folds `mov r, 0; setcc r8; ...; test r, r; jcc/cmovcc` into direct reuse of the still-live
/// EFLAGS (rewriting `je`/`jne`/`cmove`/`cmovne`/`sete`/`setne` to `cc`/`!cc`), deleting `test r, r`
/// and any dead `setcc` + `mov r, 0` when `r` is dead on all paths.
fn setccFlagReusePass(
    items: []Inst,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
    win: bool,
) void {
    recomputeIncoming(items, landing_pads, tables, incoming);
    var gpr_zero: u16 = 0;
    var zero_idx: [16]u32 = @splat(NONE);
    var active: [16]?SetccEntry = @splat(null);
    for (items, 0..) |*it, i| {
        if (it.dead) continue;
        if (incoming[i] != 0) {
            gpr_zero = 0;
            zero_idx = @splat(NONE);
            active = @splat(null);
        }
        if (matchTestSelf(it)) |t| {
            if (!it.pinned and incoming[i] == 0) {
                if (active[t.reg]) |entry| {
                    const next = nextLive(items, i);
                    const mode: CcRewrite = .{ .setcc_test = entry.cc };
                    if (next < items.len and rewriteFlagConsumers(items, incoming, next, mode, false)) {
                        assert(rewriteFlagConsumers(items, incoming, next, mode, true));
                        it.dead = true;
                        if (killDeadSetcc(items, landing_pads, tables, incoming, entry, t.reg, win)) {
                            active[t.reg] = null;
                        }
                        continue;
                    }
                }
            }
            active = @splat(null);
            continue;
        }
        if (matchSetccReg8(it)) |s| {
            const bit: u16 = @as(u16, 1) << s.reg;
            if ((gpr_zero & bit) != 0) {
                active[s.reg] = .{ .cc = s.cc, .setcc_idx = @intCast(i), .zero_idx = zero_idx[s.reg] };
            } else {
                active[s.reg] = null;
            }
            gpr_zero &= ~bit;
            zero_idx[s.reg] = NONE;
            continue;
        }
        if (matchGprZero(it)) |z| {
            const bit: u16 = @as(u16, 1) << z.reg;
            gpr_zero |= bit;
            zero_idx[z.reg] = if (!z.sets_flags) @intCast(i) else NONE;
            if (z.sets_flags) {
                active = @splat(null);
            } else {
                active[z.reg] = null;
            }
            continue;
        }
        if (it.kind == .jcc) continue;
        if (matchMov64(it)) |m| {
            const src_bit: u16 = @as(u16, 1) << m.src;
            const dst_bit: u16 = @as(u16, 1) << m.dst;
            if ((gpr_zero & src_bit) != 0) gpr_zero |= dst_bit else gpr_zero &= ~dst_bit;
            zero_idx[m.dst] = NONE;
            active[m.dst] = if (active[m.src]) |e| .{ .cc = e.cc, .setcc_idx = NONE, .zero_idx = NONE } else null;
            continue;
        }
        if (it.kind != .normal or isBlockBoundary(it) or it.step.kind == .call or it.step.kind == .call_reg or
            it.step.kind == .syscall)
        {
            gpr_zero = 0;
            zero_idx = @splat(NONE);
            active = @splat(null);
            continue;
        }
        if (modifiesFlags(it)) active = @splat(null);
        for ([_]u8{ it.step.rd, it.step.rd2 }) |w| {
            if (w < 16 and w != 4) {
                const r: u4 = @intCast(w);
                gpr_zero &= ~(@as(u16, 1) << r);
                zero_idx[r] = NONE;
                active[r] = null;
            }
        }
    }
}

const RegCmp = struct { lhs: u4, rhs: u4 };
const ImmCmp = struct { reg: u4, imm: i32 };

const ActiveCmp = union(enum) {
    reg64: RegCmp,
    reg32: RegCmp,
    imm64: ImmCmp,
    imm32: ImmCmp,

    fn sameAs(a: ActiveCmp, b: ActiveCmp) bool {
        return switch (a) {
            .reg64 => |x| b == .reg64 and x.lhs == b.reg64.lhs and x.rhs == b.reg64.rhs,
            .reg32 => |x| b == .reg32 and x.lhs == b.reg32.lhs and x.rhs == b.reg32.rhs,
            .imm64 => |x| b == .imm64 and x.reg == b.imm64.reg and x.imm == b.imm64.imm,
            .imm32 => |x| b == .imm32 and x.reg == b.imm32.reg and x.imm == b.imm32.imm,
        };
    }

    fn swappedOf(a: ActiveCmp, b: ActiveCmp) bool {
        return switch (a) {
            .reg64 => |x| b == .reg64 and x.lhs == b.reg64.rhs and x.rhs == b.reg64.lhs,
            .reg32 => |x| b == .reg32 and x.lhs == b.reg32.rhs and x.rhs == b.reg32.lhs,
            .imm64, .imm32 => false,
        };
    }

    fn clobberedBy(self: ActiveCmp, it: *const Inst) bool {
        const w0 = it.step.rd;
        const w1 = it.step.rd2;
        return switch (self) {
            .reg64, .reg32 => |x| w0 == x.lhs or w0 == x.rhs or w1 == x.lhs or w1 == x.rhs,
            .imm64, .imm32 => |x| w0 == x.reg or w1 == x.reg,
        };
    }
};

/// Matches 32/64-bit register-register `cmp r, r` and register-immediate `cmp r, imm`, excluding RSP (`4`).
fn matchCmp(it: *const Inst) ?ActiveCmp {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 2) return null;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        at = 1;
        if (at + 1 >= it.len) return null;
    }
    const wide = (rex & 8) != 0;
    const op = it.bytes[at];
    const modrm = it.bytes[at + 1];
    if ((modrm >> 6) != 3) return null;
    if (op == 0x39 or op == 0x3b) {
        if (at + 2 != it.len or (rex & 2) != 0) return null;
        const reg: u4 = @intCast(((modrm >> 3) & 7) | ((rex >> 2 & 1) << 3));
        const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
        if (reg == 4 or rm == 4) return null;
        const lhs = if (op == 0x39) rm else reg;
        const rhs = if (op == 0x39) reg else rm;
        return if (wide) .{ .reg64 = .{ .lhs = lhs, .rhs = rhs } } else .{ .reg32 = .{ .lhs = lhs, .rhs = rhs } };
    }
    if ((op == 0x83 and at + 3 == it.len) or (op == 0x81 and at + 6 == it.len)) {
        if ((rex & 6) != 0 or (modrm & 0xf8) != 0xf8) return null;
        const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
        if (rm == 4) return null;
        const imm: i32 = if (op == 0x83)
            @as(i8, @bitCast(it.bytes[at + 2]))
        else
            mem.readInt(i32, it.bytes[at + 2 ..][0..4], .little);
        return if (wide) .{ .imm64 = .{ .reg = rm, .imm = imm } } else .{ .imm32 = .{ .reg = rm, .imm = imm } };
    }
    return null;
}

fn swapCmpCc(cc: u4) ?u4 {
    return switch (cc) {
        0x2 => 0x7, // b  <-> a
        0x3 => 0x6, // ae <-> be
        0x4 => 0x4, // e
        0x5 => 0x5, // ne
        0x6 => 0x3, // be <-> ae
        0x7 => 0x2, // a  <-> b
        0xc => 0xf, // l  <-> g
        0xd => 0xe, // ge <-> le
        0xe => 0xd, // le <-> ge
        0xf => 0xc, // g  <-> l
        else => null,
    };
}

const RmwAlu = union(enum) {
    imm: struct { ext: u3, val: i32 },
    reg: struct { rm_r_op: u8, src: u4 },
};

/// Matches a plain 32-bit or 64-bit register ALU instruction (`add`/`or`/`and`/`sub`/`xor`)
/// updating `dst` with matching width, either against an immediate or another non-RSP GPR `src != dst`.
fn matchRmwAlu(it: *const Inst, dst: u4, wide: bool) ?RmwAlu {
    if (it.kind != .normal or it.ref_idx != NONE or it.len < 2 or it.len > 7) return null;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        if ((rex & 2) != 0) return null;
        at = 1;
        if (at + 1 >= it.len) return null;
    }
    if (((rex & 8) != 0) != wide) return null;
    const op = it.bytes[at];
    const modrm = it.bytes[at + 1];
    if ((modrm >> 6) != 3) return null;
    const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
    if ((op == 0x83 and at + 3 == it.len) or (op == 0x81 and at + 6 == it.len)) {
        if ((rex & 4) != 0 or rm != dst) return null;
        const ext: u3 = @intCast((modrm >> 3) & 7);
        if (ext != 0 and ext != 1 and ext != 4 and ext != 5 and ext != 6) return null;
        const val: i32 = if (op == 0x83)
            @as(i8, @bitCast(it.bytes[at + 2]))
        else
            mem.readInt(i32, it.bytes[at + 2 ..][0..4], .little);
        return .{ .imm = .{ .ext = ext, .val = val } };
    }
    if (at + 2 != it.len) return null;
    const reg: u4 = @intCast(((modrm >> 3) & 7) | ((rex >> 2 & 1) << 3));
    return switch (op) {
        0x01, 0x09, 0x21, 0x29, 0x31 => if (rm == dst and reg != dst and reg != 4)
            .{ .reg = .{ .rm_r_op = op, .src = reg } }
        else
            null,
        else => null,
    };
}

/// True when `st` is a plain 32/64-bit `mov [mem], src_reg` (`0x89`) with the exact same width
/// and encoded memory operand (REX X/B, ModRM mod/rm, SIB, disp) as plain load `ld`.
fn matchPlainGprStoreSameMem(st: *const Inst, ld: *const Inst, src_reg: u4, wide: bool) bool {
    if (st.kind != .normal or st.ref_idx != NONE or st.len < 2) return false;
    const s = st.step;
    if (s.kind != .store or s.width != ld.step.width or s.rd != NO or s.rd2 != NO) return false;
    if (s.flags_out or s.flags_in or s.flags_clobber) return false;
    const st_has_rex = (st.bytes[0] & 0xf0) == 0x40;
    const ld_has_rex = (ld.bytes[0] & 0xf0) == 0x40;
    const st_rex: u8 = if (st_has_rex) st.bytes[0] else 0x40;
    const ld_rex: u8 = if (ld_has_rex) ld.bytes[0] else 0x40;
    const st_op_at: usize = @intFromBool(st_has_rex);
    const ld_op_at: usize = @intFromBool(ld_has_rex);
    if (st_op_at + 1 >= st.len or st.bytes[st_op_at] != 0x89) return false;
    if (((st_rex & 8) != 0) != wide) return false;
    const st_modrm = st.bytes[st_op_at + 1];
    const st_reg: u4 = @intCast(((st_modrm >> 3) & 7) | ((st_rex >> 2 & 1) << 3));
    if (st_reg != src_reg) return false;
    if ((st_rex & 0x03) != (ld_rex & 0x03)) return false;
    if ((st_modrm & 0xc7) != (ld.bytes[ld_op_at + 1] & 0xc7)) return false;
    return mem.eql(u8, st.bytes[st_op_at + 2 .. st.len], ld.bytes[ld_op_at + 2 .. ld.len]);
}

fn writeMemRmwImm(dst_it: *Inst, load_it: *const Inst, wide: bool, ext: u3, imm: i32) bool {
    const has_rex = (load_it.bytes[0] & 0xf0) == 0x40;
    const modrm_at: usize = @as(usize, @intFromBool(has_rex)) + 1;
    assert(modrm_at < load_it.len);
    const addr_len: usize = load_it.len - modrm_at;
    const old_rex: u8 = if (has_rex) load_it.bytes[0] else 0x40;
    const new_rex: u8 = 0x40 | (old_rex & 0x03) | (if (wide) @as(u8, 0x08) else 0);
    const new_op: u8, const imm_len: usize = if (math.cast(i8, imm) != null) .{ 0x83, 1 } else .{ 0x81, 4 };
    const rex_len: usize = @intFromBool(new_rex != 0x40);
    const total_len: usize = rex_len + 1 + addr_len + imm_len;
    if (total_len > 15) return false;
    var out: [15]u8 = undefined;
    var p: usize = 0;
    if (rex_len != 0) {
        out[p] = new_rex;
        p += 1;
    }
    out[p] = new_op;
    p += 1;
    @memcpy(out[p .. p + addr_len], load_it.bytes[modrm_at..load_it.len]);
    out[p] = (out[p] & 0xc7) | (@as(u8, ext) << 3);
    p += addr_len;
    if (imm_len == 1) {
        out[p] = @bitCast(@as(i8, @intCast(imm)));
    } else {
        mem.writeInt(i32, out[p..][0..4], imm, .little);
    }
    writeEncodedInst(dst_it, out[0..total_len]);
    return true;
}

/// Folds dead-temporary `mov tmp, [mem]; add/or/and/sub/xor tmp, imm/reg; mov [mem], tmp` into a
/// single memory-destination read-modify-write ALU instruction with identical flags and address.
fn rmwMemAluPass(
    items: []Inst,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
    win: bool,
) void {
    recomputeIncoming(items, landing_pads, tables, incoming);
    for (items, 0..) |*it, i| {
        if (it.dead or it.pinned) continue;
        const ld = matchPlainGprLoad(it) orelse continue;
        if (ld.dst == it.step.base or ld.dst == it.step.index) continue;
        const mid = nextLive(items, i);
        if (mid >= items.len or incoming[mid] != 0 or items[mid].pinned or items[mid].cold != it.cold) continue;
        const alu = matchRmwAlu(&items[mid], ld.dst, ld.wide) orelse continue;
        const st = nextLive(items, mid);
        if (st >= items.len or incoming[st] != 0 or items[st].pinned or items[st].cold != it.cold) continue;
        if (!matchPlainGprStoreSameMem(&items[st], it, ld.dst, ld.wide)) continue;
        const after = nextLive(items, st);
        if (after >= items.len or !gprDeadCfg(items, after, ld.dst, win)) continue;
        const ok = switch (alu) {
            .imm => |im| writeMemRmwImm(&items[st], it, ld.wide, im.ext, im.val),
            .reg => |rg| rewriteMemAluCmp(&items[st], it, rg.rm_r_op, rg.src, ld.wide),
        };
        if (!ok) continue;
        items[mid].dead = true;
        killAndRedirect(items, landing_pads, tables, incoming, i, st);
    }
}

/// Eliminates redundant `cmp` (`r64/r32` reg-reg and reg-imm, including swapped reg operands with
/// swappable consumers) across flag-preserving instructions, `jcc` fallthrough, and
/// single-predecessor forward `jcc`/`jmp` targets preceded by an unconditional terminator.
fn redundantCmpPass(
    scratch: Allocator,
    items: []Inst,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
) Allocator.Error!void {
    recomputeIncoming(items, landing_pads, tables, incoming);
    const entry = firstLive(items);
    const pred_cmp = try scratch.alloc(?ActiveCmp, items.len);
    @memset(pred_cmp, null);
    var active: ?ActiveCmp = null;
    for (items, 0..) |*it, i| {
        if (it.dead) continue;
        if (incoming[i] != 0) {
            const no_fallthrough = if (prevLive(items, i)) |p| isUnconditionalTerm(&items[p]) else true;
            active = if (i != entry and incoming[i] == 1 and no_fallthrough) pred_cmp[i] else null;
        }
        if (matchCmp(it)) |cur| {
            if (!it.pinned and active != null) {
                const prev = active.?;
                const next = nextLive(items, i);
                if (next < items.len and cur.sameAs(prev)) {
                    killAndRedirect(items, landing_pads, tables, incoming, i, next);
                    continue;
                }
                if (next < items.len and cur.swappedOf(prev) and
                    rewriteFlagConsumers(items, incoming, next, .swap_cmp, false))
                {
                    assert(rewriteFlagConsumers(items, incoming, next, .swap_cmp, true));
                    killAndRedirect(items, landing_pads, tables, incoming, i, next);
                    continue;
                }
            }
            active = cur;
            continue;
        }
        if (it.kind == .jcc) {
            if (active != null and it.target_idx > i and it.target_idx < items.len and incoming[it.target_idx] == 1) {
                pred_cmp[it.target_idx] = active;
            }
            continue;
        }
        if (it.kind == .jmp and it.ref_idx == NONE) {
            if (active != null and it.target_idx > i and it.target_idx < items.len and incoming[it.target_idx] == 1) {
                pred_cmp[it.target_idx] = active;
            }
            active = null;
            continue;
        }
        if (it.kind != .normal or isBlockBoundary(it) or modifiesFlags(it)) {
            active = null;
            continue;
        }
        if (active) |prev| {
            if (prev.clobberedBy(it)) active = null;
        }
    }
}

/// Eliminates redundant `test r64, r64` / `test r32, r32` (including folded `cmp r64, 0`) after a
/// 32/64-bit flag-setting ALU/BMI/shift op writing `r` (or an earlier `test r, r`), across
/// flag-preserving instructions, `jcc` fallthrough, and single-predecessor forward `jcc`/`jmp` targets.
fn redundantTestPass(
    scratch: Allocator,
    items: []Inst,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
) Allocator.Error!void {
    recomputeIncoming(items, landing_pads, tables, incoming);
    const entry = firstLive(items);
    const pred_test = try scratch.alloc(?ActiveTest, items.len);
    @memset(pred_test, null);
    var flag_alu: ?ActiveTest = null;
    for (items, 0..) |*it, i| {
        if (it.dead) continue;
        if (incoming[i] != 0) {
            const no_fallthrough = if (prevLive(items, i)) |p| isUnconditionalTerm(&items[p]) else true;
            flag_alu = if (i != entry and incoming[i] == 1 and no_fallthrough) pred_test[i] else null;
        }
        if (matchTestSelf(it)) |t| {
            if (!it.pinned and flag_alu != null and flag_alu.?.reg == t.reg) {
                if (activeTestFlags(flag_alu.?, t.width32)) |eff_flags| {
                    const next = nextLive(items, i);
                    if (next < items.len and flagConsumersSafe(items, next, eff_flags)) {
                        killAndRedirect(items, landing_pads, tables, incoming, i, next);
                        continue;
                    }
                }
            }
            flag_alu = .{
                .reg = t.reg,
                .width32 = t.width32,
                .zero_ext64 = false,
                .is_zero = false,
                .flags = .all_logic,
            };
            continue;
        }
        if (matchFlagAlu(it)) |alu| {
            flag_alu = alu;
            continue;
        }
        if (it.kind == .jcc) {
            if (flag_alu != null and it.target_idx > i and it.target_idx < items.len and incoming[it.target_idx] == 1) {
                pred_test[it.target_idx] = flag_alu;
            }
            continue;
        }
        if (it.kind == .jmp and it.ref_idx == NONE) {
            if (flag_alu != null and it.target_idx > i and it.target_idx < items.len and incoming[it.target_idx] == 1) {
                pred_test[it.target_idx] = flag_alu;
            }
            flag_alu = null;
            continue;
        }
        if (it.kind != .normal or isBlockBoundary(it) or modifiesFlags(it)) {
            flag_alu = null;
            continue;
        }
        if (flag_alu) |alu| {
            if (it.step.rd == alu.reg or it.step.rd2 == alu.reg) flag_alu = null;
        }
    }
}

fn writeXorZero32(it: *Inst, reg: u4) void {
    assert(reg != 4);
    const low: u8 = reg & 7;
    const modrm: u8 = 0xc0 | (low << 3) | low;
    if (reg >= 8) {
        it.bytes[0..3].* = .{ 0x45, 0x31, modrm };
        it.len = 3;
    } else {
        it.bytes[0..2].* = .{ 0x31, modrm };
        it.len = 2;
    }
    it.step = .{ .kind = .imm, .rd = reg, .imm = 0, .flags_out = true };
}

const TestImm = struct { reg: u4, wide: bool, imm: u32 };

fn matchTestImm32Or64(it: *const Inst) ?TestImm {
    if (it.kind != .normal or it.ref_idx != NONE or (it.len != 6 and it.len != 7)) return null;
    var at: usize = 0;
    var rex: u8 = 0;
    if ((it.bytes[0] & 0xf0) == 0x40) {
        rex = it.bytes[0];
        if ((rex & 6) != 0) return null;
        at = 1;
    }
    if (at + 6 != it.len or it.bytes[at] != 0xf7) return null;
    const modrm = it.bytes[at + 1];
    if ((modrm >> 6) != 3 or ((modrm >> 3) & 7) != 0) return null;
    const rm: u4 = @intCast((modrm & 7) | ((rex & 1) << 3));
    if (rm == 4) return null;
    return .{
        .reg = rm,
        .wide = (rex & 8) != 0,
        .imm = mem.readInt(u32, it.bytes[at + 2 ..][0..4], .little),
    };
}

/// Folds `test r32, 0xffffffff` and `test r64, -1` (6/7 bytes) into 2/3-byte
/// `test r32, r32` / `test r64, r64` with identical status flags, unlocking
/// downstream `deadMovePass` / `foldLeaAndSpillLoadPass` / `redundantTestPass`.
fn foldTestAllOnes(it: *Inst) bool {
    if (it.pinned) return false;
    const t = matchTestImm32Or64(it) orelse return false;
    if (t.imm != 0xffff_ffff) return false;
    writeTestSelf(it, t.reg, !t.wide);
    return true;
}

/// Compacts `test r32/r64, imm` (`0..0x7f`, or `0x80..0xff` when consumers only read ZF) into
/// 2/3/4-byte `test r8, imm8` (`0xa8` for `al`, `[REX] 0xf6 /0` otherwise).
fn compactTestImm8(items: []Inst, i: usize) bool {
    const it = &items[i];
    const t = matchTestImm32Or64(it) orelse return false;
    if (t.imm > 0xff) return false;
    if (t.imm >= 0x80) {
        const next = nextLive(items, i);
        if (next >= items.len or !flagConsumersSafe(items, next, .zf_only)) return false;
    }
    const imm8: u8 = @intCast(t.imm);
    const reg_u8: u8 = t.reg;
    if (reg_u8 == 0) {
        writeEncodedInst(it, &.{ 0xa8, imm8 });
    } else if (reg_u8 < 4) {
        writeEncodedInst(it, &.{ 0xf6, 0xc0 | reg_u8, imm8 });
    } else {
        writeEncodedInst(it, &.{ 0x40 | (reg_u8 >> 3), 0xf6, 0xc0 | (reg_u8 & 7), imm8 });
    }
    return true;
}

/// Compacts `mov r32/r64, 0` (5/6/10 bytes) to 2/3-byte `xor r32, r32` whenever status flags are dead,
/// or by hoisting it ahead of an immediately preceding pure flag-setting `cmp`/`test`/`ucomis*` that
/// neither reads nor writes `r` (turning `cmp; mov r, 0; setcc` into `xor r32, r32; cmp; setcc`),
/// and compacts `test r32/r64, imm8` into 2/3/4-byte `test r8, imm8`.
fn compactZeroMovPass(
    items: []Inst,
    landing_pads: []u32,
    tables: []DecodedTable,
    incoming: []u32,
) void {
    recomputeIncoming(items, landing_pads, tables, incoming);
    for (items, 0..) |*it, i| {
        if (it.dead or it.pinned or it.jt_idx != NONE) continue;
        if (compactTestImm8(items, i)) continue;
        const reg = matchMovZero(it) orelse continue;
        if (flagsDead(items, nextLive(items, i))) {
            writeXorZero32(it, reg);
            continue;
        }
        if (incoming[i] != 0) continue;
        const prev_idx = prevLive(items, i) orelse continue;
        const prev = &items[prev_idx];
        if (prev.pinned or prev.kind != .normal or prev.ref_idx != NONE or prev.jt_idx != NONE) continue;
        if (prev.cold != it.cold or prev.step.flags_in) continue;
        if (prev.step.kind != .op and prev.step.kind != .load) continue;
        if (prev.step.rd != NO or prev.step.rd2 != NO) continue;
        if (!clobbersAllStatusFlags(prev) or readsGpr(prev, reg)) continue;
        writeXorZero32(it, reg);
        const saved_bytes = prev.bytes;
        const saved_len = prev.len;
        const saved_step = prev.step;
        prev.bytes = it.bytes;
        prev.len = it.len;
        prev.step = it.step;
        it.bytes = saved_bytes;
        it.len = saved_len;
        it.step = saved_step;
    }
}

fn stepReadsLoc(s: check.Step, loc: u8) bool {
    if (loc == NO or loc == check.ZERO) return false;
    if (s.a == loc or s.b == loc or s.c == loc or s.base == loc or s.index == loc) return true;
    if (s.kind == .store and s.rd2 == loc) return true;
    return false;
}

fn stepTouchesFp(s: check.Step) bool {
    inline for (.{ s.rd, s.rd2, s.a, s.b, s.c }) |loc| {
        if (loc >= FP and loc < FP + 32) return true;
    }
    return false;
}

fn stepTouchesMem(s: check.Step) bool {
    return s.kind == .load or s.kind == .store or s.mem_arith != .none;
}

fn sameInstBytes(a: *const Inst, b: *const Inst) bool {
    return a.len == b.len and mem.eql(u8, a.bytes[0..a.len], b.bytes[0..b.len]);
}

fn isHoistableBranchPrefix(it: *const Inst) bool {
    if (it.dead or it.pinned or it.kind != .normal) return false;
    if (it.ref_idx != NONE or it.jt_idx != NONE or it.len == 0) return false;
    if (isBlockBoundary(it) or isRipRelative(it.bytes[0..it.len])) return false;
    var at: usize = 0;
    while (at < it.len) : (at += 1) {
        switch (it.bytes[at]) {
            0xf0, 0x64, 0x65 => return false,
            0x66, 0xf2, 0xf3 => {},
            else => break,
        }
    }
    if (at < it.len and (it.bytes[at] & 0xf0) == 0x40) at += 1;
    if (at >= it.len or it.bytes[at] == 0x86 or it.bytes[at] == 0x87) return false;
    const s = it.step;
    if (s.flags_in or s.flags_clobber or s.flags_ovf_only) return false;
    if (s.rd == 4 or s.rd == SP or s.rd2 == 4 or s.rd2 == SP) return false;
    if (stepTouchesMem(s) and s.base == NO and s.index == NO) return false;
    return switch (s.kind) {
        .move, .imm, .insert, .add, .op, .mask, .vzeroupper, .load, .store => true,
        else => false,
    };
}

fn isFusibleFlagSetter(prev: *const Inst) bool {
    if (prev.dead or prev.kind != .normal or !clobbersAllStatusFlags(prev)) return false;
    return !stepTouchesFp(prev.step);
}

fn canHoistBeforePrev(prev: *const Inst, x: *const Inst) bool {
    if (prev.dead or prev.pinned or prev.kind != .normal) return false;
    if (prev.ref_idx != NONE or prev.jt_idx != NONE) return false;
    if (prev.cold != x.cold or prev.step.flags_in) return false;
    if (prev.step.kind != .op and prev.step.kind != .load) return false;
    if (prev.step.rd2 != NO or prev.step.rd == 4 or prev.step.rd == SP) return false;
    if (!clobbersAllStatusFlags(prev)) return false;
    if (stepTouchesMem(prev.step) and stepTouchesMem(x.step)) return false;
    if (stepTouchesFp(prev.step) and (x.step.kind == .vzeroupper or stepTouchesMem(x.step))) return false;
    if (stepReadsLoc(prev.step, x.step.rd) or stepReadsLoc(prev.step, x.step.rd2)) return false;
    if (prev.step.rd != NO) {
        if (stepReadsLoc(x.step, prev.step.rd)) return false;
        if (x.step.rd == prev.step.rd or x.step.rd2 == prev.step.rd) return false;
    }
    return true;
}

fn worthBreakingFusion(
    items: []const Inst,
    incoming: []const u32,
    fall_i: usize,
    taken_i: usize,
    hoisted: usize,
) bool {
    const nf = nextLive(items, fall_i);
    const nt = nextLive(items, taken_i);
    if (nt < items.len and items[nt].kind == .jmp and items[nt].ref_idx == NONE) return true;
    if (nf < items.len and items[nf].kind == .jmp and items[nf].ref_idx == NONE) {
        const after_nf = nextLive(items, nf);
        if (items[nf].target_idx == after_nf or nt == after_nf or after_nf == taken_i) return true;
    }
    if (hoisted + 1 < 8 and
        nf < items.len and
        nt < items.len and
        nf != nt and
        incoming[nf] == 0 and
        incoming[nt] == 0 and
        isHoistableBranchPrefix(&items[nf]) and
        isHoistableBranchPrefix(&items[nt]) and
        !items[nf].step.flags_out and
        sameInstBytes(&items[nf], &items[nt]))
    {
        return true;
    }
    return false;
}

/// Hoists identical non-control prefix instructions shared by a conditional branch's fallthrough
/// and sole-predecessor taken arm ahead of the preceding pure flag-setter (preserving `cmp+jcc`
/// macro-fusion) or ahead of `jcc` when flag-preserving and fusion is unaffected or a trampoline
/// jump is exposed for `controlFlow` to eliminate.
fn hoistBranchPrefixPass(
    items: []Inst,
    landing_pads: []const u32,
    tables: []const DecodedTable,
    incoming: []u32,
) void {
    recomputeIncoming(items, landing_pads, tables, incoming);
    const entry = firstLive(items);
    var i: usize = 0;
    while (i < items.len) : (i += 1) {
        if (items[i].dead or items[i].kind != .jcc or items[i].pinned) continue;
        if (items[i].ref_idx != NONE or items[i].jt_idx != NONE) continue;
        var jcc_idx = i;
        var prev_opt: ?usize = if (incoming[jcc_idx] == 0) prevLive(items, jcc_idx) else null;
        var can_before_prev = prev_opt != null;
        var hoisted: usize = 0;
        while (hoisted < 8) {
            const jcc = &items[jcc_idx];
            const fall_i = nextLive(items, jcc_idx);
            const taken_i: usize = jcc.target_idx;
            if (fall_i >= items.len or taken_i >= items.len or fall_i == taken_i) break;
            if (taken_i == entry or taken_i == jcc_idx) break;
            if (prev_opt) |p| if (taken_i == p) break;
            if (incoming[fall_i] != 0 or incoming[taken_i] != 1) break;
            const prev_taken = prevLive(items, taken_i) orelse break;
            if (!isUnconditionalTerm(&items[prev_taken])) break;
            const fall = &items[fall_i];
            const taken = &items[taken_i];
            if (fall.cold != jcc.cold) break;
            if (!isHoistableBranchPrefix(fall) or !isHoistableBranchPrefix(taken)) break;
            if (!sameInstBytes(fall, taken)) break;
            const next_taken = nextLive(items, taken_i);
            if (next_taken >= items.len or next_taken == jcc_idx or next_taken == fall_i) break;
            if (prev_opt) |p| if (next_taken == p) break;

            const use_prev = if (can_before_prev) blk: {
                const p = prev_opt.?;
                if (!canHoistBeforePrev(&items[p], fall)) break :blk false;
                if (fall.step.flags_out) {
                    const next_fall = nextLive(items, fall_i);
                    if (next_fall >= items.len) break :blk false;
                    if (!flagsDead(items, next_fall) or !flagsDead(items, next_taken)) break :blk false;
                }
                break :blk true;
            } else false;

            if (use_prev) {
                const p = prev_opt.?;
                const saved_prev = items[p];
                var saved_jcc = items[jcc_idx];
                const saved_x = items[fall_i];
                saved_jcc.target_idx = @intCast(next_taken);
                items[p] = saved_x;
                items[jcc_idx] = saved_prev;
                items[fall_i] = saved_jcc;
                items[taken_i].dead = true;
                incoming[taken_i] -= 1;
                incoming[next_taken] +|= 1;
                prev_opt = jcc_idx;
                jcc_idx = fall_i;
                hoisted += 1;
                continue;
            }

            if (fall.step.flags_out) break;
            const fusible_prev = if (can_before_prev)
                isFusibleFlagSetter(&items[prev_opt.?])
            else if (hoisted == 0)
                if (prevLive(items, jcc_idx)) |p| isFusibleFlagSetter(&items[p]) else false
            else
                false;
            if (fusible_prev and !worthBreakingFusion(items, incoming, fall_i, taken_i, hoisted)) {
                break;
            }
            var saved_jcc = items[jcc_idx];
            const saved_x = items[fall_i];
            saved_jcc.target_idx = @intCast(next_taken);
            items[jcc_idx] = saved_x;
            items[fall_i] = saved_jcc;
            items[taken_i].dead = true;
            incoming[taken_i] -= 1;
            incoming[next_taken] +|= 1;
            can_before_prev = false;
            prev_opt = null;
            jcc_idx = fall_i;
            hoisted += 1;
        }
        i = jcc_idx;
    }
}

const LayoutSizes = struct { code_total: u32, total: u32 };

/// Partitions trailing cold chunks `[cold_start .. live.len)` when unwind landings are present:
/// moves cold chunks decoupled from hot-side landings after hot-coupled landing chunks so
/// `findColdSplitIdx` can split them out without crossing any LSDA `(call, pad)` pair.
fn sinkDecoupledColdChunks(
    scratch: Allocator,
    live: []Inst,
    landing_calls: []u32,
    landing_pads: []u32,
    tables: []DecodedTable,
    outlined: *bool,
) Allocator.Error![]Inst {
    if (landing_calls.len == 0 or tables.len != 0 or live.len < 2) return live;
    const entry = firstLive(live);
    if (entry >= live.len) return live;

    var cold_start = live.len;
    var i = live.len;
    while (i > entry) {
        i -= 1;
        if (live[i].dead) continue;
        if (!live[i].cold) break;
        cold_start = i;
    }
    if (cold_start >= live.len or cold_start <= entry) return live;

    // Advance to the first instruction after an unconditional terminator so chunks have zero fallthrough.
    var pos = cold_start;
    while (pos < live.len) {
        if (!live[pos].dead) {
            if (prevLive(live, pos)) |p| {
                if (isUnconditionalTerm(&live[p])) break;
            }
        }
        pos += 1;
    }
    if (pos >= live.len) return live;

    var chunks: ArrayListUnmanaged(ColdRange) = .empty;
    const inst_chunk = try scratch.alloc(u32, live.len);
    @memset(inst_chunk, NONE);
    while (pos < live.len) {
        while (pos < live.len and live[pos].dead) : (pos += 1) {}
        if (pos >= live.len) break;
        const c_start = pos;
        var c_end: usize = NONE;
        while (pos < live.len) : (pos += 1) {
            if (live[pos].dead) continue;
            if (isUnconditionalTerm(&live[pos])) {
                c_end = pos;
                pos += 1;
                break;
            }
        }
        if (c_end == NONE) return live;
        const cid: u32 = @intCast(chunks.items.len);
        try chunks.append(scratch, .{ .start = c_start, .end = c_end });
        for (c_start..c_end + 1) |k| {
            if (!live[k].dead) inst_chunk[k] = cid;
        }
    }
    if (chunks.items.len < 2) return live;

    const coupled = try scratch.alloc(bool, chunks.items.len);
    @memset(coupled, false);
    for (0..chunks.items.len + 1) |_| {
        var changed = false;
        for (landing_calls, landing_pads) |c, p| {
            const cc = inst_chunk[c];
            const cp = inst_chunk[p];
            const c_hot = cc == NONE or coupled[cc];
            const p_hot = cp == NONE or coupled[cp];
            if (c_hot and cp != NONE and !coupled[cp]) {
                coupled[cp] = true;
                changed = true;
            }
            if (p_hot and cc != NONE and !coupled[cc]) {
                coupled[cc] = true;
                changed = true;
            }
        }
        if (!changed) break;
    }

    var last_coupled: ?usize = null;
    for (coupled, 0..) |is_c, cid| {
        if (is_c) last_coupled = cid;
    }
    const cutoff = last_coupled orelse return live;

    var ranges: ArrayListUnmanaged(ColdRange) = .empty;
    const moved = try scratch.alloc(bool, live.len);
    @memset(moved, false);
    for (chunks.items[0..cutoff], 0..) |r, cid| {
        if (coupled[cid]) continue;
        try ranges.append(scratch, r);
        for (r.start..r.end + 1) |k| {
            if (!live[k].dead) moved[k] = true;
        }
    }
    if (ranges.items.len == 0) return live;

    const old_to_new = try scratch.alloc(u32, live.len);
    const reordered = try scratch.alloc(Inst, live.len);
    outlined.* = true;
    return applyColdOutline(live, moved, ranges.items, reordered, old_to_new, landing_calls, landing_pads, tables);
}

/// Finds the earliest live instruction index `split_idx` separating a non-empty hot prefix
/// `[0 .. split_idx)` from a non-empty all-cold tail `[split_idx .. items.len)` such that:
/// - no jump tables exist in the function,
/// - zero fallthrough crosses `split_idx` (preceding live instruction is an unconditional terminator),
/// - no unwind landing crosses `split_idx` and no cold landing pad sits at offset 0 of cold,
/// - at least one hot branch targets the cold tail, and cold tail size exceeds cross-split widening.
fn findColdSplitIdx(
    items: []const Inst,
    landing_calls: []const u32,
    landing_pads: []const u32,
    tables: []const DecodedTable,
) u32 {
    if (tables.len != 0 or items.len < 2) return NONE;
    const entry = firstLive(items);
    if (entry >= items.len) return NONE;

    var cold_start = items.len;
    var i = items.len;
    while (i > entry) {
        i -= 1;
        if (items[i].dead) continue;
        if (!items[i].cold) break;
        cold_start = i;
    }
    if (cold_start >= items.len or cold_start <= entry) return NONE;

    var cand = cold_start;
    while (cand < items.len) {
        if (items[cand].dead) {
            cand += 1;
            continue;
        }
        const prev = prevLive(items, cand) orelse {
            cand += 1;
            continue;
        };
        if (!isUnconditionalTerm(&items[prev])) {
            cand += 1;
            continue;
        }
        var next_min = cand;
        for (landing_calls, landing_pads) |c, p| {
            const c_cold = c >= cand;
            const p_cold = p >= cand;
            if (c_cold != p_cold) {
                next_min = @max(next_min, @max(c, p) + 1);
            } else if (c_cold and p == cand) {
                // DWARF LSDA encodes pad == 0 as "no landing pad", so a cold pad cannot sit at split offset 0.
                next_min = @max(next_min, p + 1);
            }
        }
        if (next_min > cand) {
            cand = next_min;
            continue;
        }
        break;
    }
    if (cand >= items.len) return NONE;

    var hot_to_cold: usize = 0;
    var widening_bytes: usize = 0;
    for (items[0..cand]) |it| {
        if (it.dead or (it.kind != .jmp and it.kind != .jcc)) continue;
        if (it.target_idx >= cand) {
            hot_to_cold += 1;
            widening_bytes += if (it.kind == .jcc) 4 else 3;
        }
    }
    if (hot_to_cold == 0) return NONE;

    var cold_min_bytes: usize = 0;
    for (items[cand..]) |it| {
        if (it.dead) continue;
        cold_min_bytes += switch (it.kind) {
            .jmp, .jcc => 2,
            .normal, .opaque_run => it.len,
        };
    }
    if (cold_min_bytes <= widening_bytes) return NONE;
    return @intCast(cand);
}

fn layoutAndRelax(
    items: []Inst,
    tables: []DecodedTable,
    split_idx: u32,
    align_loops: bool,
) x86.CodegenError!LayoutSizes {
    var branch_count: usize = 0;
    for (items, 0..) |*it, i| {
        if (it.dead) continue;
        if (it.kind == .jmp or it.kind == .jcc) {
            const crosses_split = split_idx != NONE and ((i < split_idx) != (it.target_idx < split_idx));
            it.is_short = !crosses_split;
            branch_count += 1;
            // Align only hot loop headers; cold blocks and cold functions stay dense and 1-byte packed.
            if (align_loops and it.target_idx <= i and !crosses_split and
                !items[it.target_idx].cold and (split_idx == NONE or it.target_idx < split_idx))
            {
                items[it.target_idx].align16 = true;
            }
        }
    }
    // Widening is strictly monotone (`is_short: true -> false`), so at most `branch_count`
    // iterations can widen; the final pass records the settled offsets.
    var code_total: u32 = 0;
    var widened = true;
    for (0..branch_count + 1) |_| {
        var pos: u32 = 0;
        for (items) |*it| {
            if (it.dead) continue;
            if (it.align16) {
                const pad: u8 = @intCast((16 - (pos & 15)) & 15);
                it.pad_before = pad;
                pos = math.add(u32, pos, pad) catch return error.BranchOutOfRange;
            } else {
                it.pad_before = 0;
            }
            it.new_off = pos;
            pos = math.add(u32, pos, it.currentLen()) catch return error.BranchOutOfRange;
        }
        code_total = pos;
        widened = false;
        for (items) |*it| {
            if (it.dead or !it.is_short or (it.kind != .jmp and it.kind != .jcc)) continue;
            const end: i64 = @as(i64, it.new_off) + @as(i64, it.currentLen());
            const disp: i64 = @as(i64, items[it.target_idx].new_off) - end;
            if (disp < -128 or disp > 127) {
                it.is_short = false;
                widened = true;
            }
        }
        if (!widened) break;
    }
    assert(!widened);
    var total = code_total;
    for (tables) |*tbl| {
        const pad: u32 = (4 - (total & 3)) & 3;
        total = math.add(u32, total, pad) catch return error.BranchOutOfRange;
        tbl.new_table_off = total;
        const bytes = math.mul(u32, @intCast(tbl.targets.len), 4) catch return error.BranchOutOfRange;
        total = math.add(u32, total, bytes) catch return error.BranchOutOfRange;
    }
    return .{ .code_total = code_total, .total = total };
}

fn emitBytes(
    out_alloc: Allocator,
    code: *ArrayListUnmanaged(u8),
    original: []const u8,
    items: []const Inst,
    tables: []const DecodedTable,
    sizes: LayoutSizes,
) x86.CodegenError!void {
    code.clearRetainingCapacity();
    try code.ensureTotalCapacity(out_alloc, sizes.total);
    for (items) |it| {
        if (it.dead) continue;
        if (it.pad_before != 0) try emitNopPad(code, out_alloc, it.pad_before);
        assert(code.items.len == it.new_off);
        switch (it.kind) {
            .normal => {
                if (it.jt_idx != NONE) {
                    assert(it.len == 7);
                    var patched = it.bytes[0..7].*;
                    const tbl_off = tables[it.jt_idx].new_table_off;
                    const delta = @as(i64, tbl_off) - (@as(i64, it.new_off) + 7);
                    const rel32 = math.cast(i32, delta) orelse return error.RipOutOfRange;
                    mem.writeInt(i32, patched[3..7], rel32, .little);
                    try code.appendSlice(out_alloc, &patched);
                } else {
                    try code.appendSlice(out_alloc, it.bytes[0..it.len]);
                }
            },
            .opaque_run => try code.appendSlice(out_alloc, original[it.old_off..][0..it.len]),
            .jmp, .jcc => {
                const len = it.currentLen();
                const delta = @as(i64, items[it.target_idx].new_off) - (@as(i64, it.new_off) + len);
                if (it.is_short) {
                    const rel8 = math.cast(i8, delta) orelse return error.BranchOutOfRange;
                    const op: u8 = if (it.kind == .jmp) 0xeb else 0x70 | @as(u8, it.cc);
                    try code.appendSlice(out_alloc, &.{ op, @bitCast(rel8) });
                } else {
                    const rel32 = math.cast(i32, delta) orelse return error.BranchOutOfRange;
                    var raw: [4]u8 = undefined;
                    mem.writeInt(i32, &raw, rel32, .little);
                    if (it.kind == .jmp) {
                        try code.append(out_alloc, 0xe9);
                    } else {
                        try code.appendSlice(out_alloc, &.{ 0x0f, 0x80 | @as(u8, it.cc) });
                    }
                    try code.appendSlice(out_alloc, &raw);
                }
            },
        }
    }
    assert(code.items.len == sizes.code_total);
    for (tables) |tbl| {
        while (code.items.len < tbl.new_table_off) try code.append(out_alloc, 0xcc);
        assert(code.items.len == tbl.new_table_off);
        for (tbl.targets) |t_idx| {
            const delta = @as(i64, items[t_idx].new_off) - @as(i64, tbl.new_table_off);
            const rel32 = math.cast(i32, delta) orelse return error.BranchOutOfRange;
            var raw: [4]u8 = undefined;
            mem.writeInt(i32, &raw, rel32, .little);
            try code.appendSlice(out_alloc, &raw);
        }
    }
    assert(code.items.len == sizes.total);
}

/// Verifies every instruction, internal branch target, jump table, relocation, and landing pad
/// in the rewritten byte stream.
fn verifyRewritten(
    scratch: Allocator,
    code: []const u8,
    code_end: u32,
    patches: Patches,
    live: []const Inst,
    tables: []const DecodedTable,
) x86.CodegenError!void {
    if (code_end > code.len) return error.WrongAllocation;
    const exec = code[0..code_end];
    const boundaries = try scratch.alloc(bool, exec.len + 1);
    @memset(boundaries, false);
    const ref_at = try scratch.alloc(u32, exec.len);
    @memset(ref_at, NONE);
    for (patches.refs, 0..) |ref, k| {
        const start = refInstStart(exec, ref) orelse return error.WrongAllocation;
        if (start >= exec.len) return error.WrongAllocation;
        ref_at[start] = @intCast(k);
    }
    const decoder = decode.Decoder{ .code = exec };
    var pos: u32 = 0;
    while (pos < exec.len) {
        boundaries[pos] = true;
        if (ref_at[pos] != NONE and isThreadRef(patches.refs[ref_at[pos]])) {
            if (pos + image.thread_site > exec.len) return error.WrongAllocation;
            pos += image.thread_site;
            continue;
        }
        const s = decoder.decode(pos) orelse return error.WrongAllocation;
        if (s.next <= pos or s.next > exec.len) return error.WrongAllocation;
        pos = s.next;
    }
    boundaries[exec.len] = true;
    pos = 0;
    while (pos < exec.len) {
        if (ref_at[pos] != NONE and isThreadRef(patches.refs[ref_at[pos]])) {
            pos += image.thread_site;
            continue;
        }
        const s = decoder.decode(pos) orelse return error.WrongAllocation;
        if ((s.kind == .jump or s.kind == .cond) and ref_at[pos] == NONE) {
            if (s.target < 0 or s.target >= exec.len or !boundaries[@intCast(s.target)]) {
                return error.WrongAllocation;
            }
        }
        pos = s.next;
    }
    for (patches.refs) |ref| {
        const start = refInstStart(exec, ref) orelse return error.WrongAllocation;
        if (!boundaries[start]) return error.WrongAllocation;
    }
    for (patches.landings) |l| {
        if (l.returns > exec.len or l.pad >= exec.len or !boundaries[l.returns] or !boundaries[l.pad]) {
            return error.WrongAllocation;
        }
    }
    if (patches.split_cold) |split| {
        if (split.offset != 0) {
            const split_off = split.offset;
            if (split_off >= exec.len or code_end != code.len or !boundaries[split_off]) return error.WrongAllocation;
            var prev_term_ok = false;
            var cross_count: usize = 0;
            pos = 0;
            while (pos < exec.len) {
                if (ref_at[pos] != NONE and isThreadRef(patches.refs[ref_at[pos]])) {
                    pos += image.thread_site;
                    continue;
                }
                const s = decoder.decode(pos) orelse return error.WrongAllocation;
                if (s.next == split_off) {
                    prev_term_ok = switch (s.kind) {
                        .ret, .trap, .jump, .jump_reg => true,
                        else => false,
                    };
                }
                if ((s.kind == .jump or s.kind == .cond) and ref_at[pos] == NONE) {
                    const target: u32 = @intCast(s.target);
                    if ((pos < split_off) != (target < split_off)) {
                        const is_jmp32 = s.next - pos == 5 and exec[pos] == 0xe9;
                        const is_jcc32 = s.next - pos == 6 and exec[pos] == 0x0f and (exec[pos + 1] & 0xf0) == 0x80;
                        if (!is_jmp32 and !is_jcc32) return error.WrongAllocation;
                        const want_disp: u32 = pos + (if (is_jmp32) @as(u32, 1) else 2);
                        if (cross_count >= split.branches.items.len) return error.WrongAllocation;
                        const br = split.branches.items[cross_count];
                        if (br.disp_off != want_disp or br.target_off != target) return error.WrongAllocation;
                        cross_count += 1;
                    }
                }
                pos = s.next;
            }
            if (!prev_term_ok or cross_count != split.branches.items.len) return error.WrongAllocation;
            for (patches.landings) |l| {
                const in_hot = l.returns <= split_off and l.pad < split_off;
                const in_cold = l.returns > split_off and l.pad > split_off;
                if (!in_hot and !in_cold) return error.WrongAllocation;
            }
        } else if (split.branches.items.len != 0) {
            return error.WrongAllocation;
        }
    }
    for (tables) |tbl| {
        const lea_off = live[tbl.lea_idx].new_off;
        if (lea_off + 7 > exec.len or !boundaries[lea_off]) return error.WrongAllocation;
        const disp = mem.readInt(i32, exec[lea_off + 3 ..][0..4], .little);
        if (@as(i64, lea_off) + 7 + disp != tbl.new_table_off) return error.WrongAllocation;
        if (tbl.new_table_off < code_end or tbl.new_table_off % 4 != 0) return error.WrongAllocation;
        if (tbl.new_table_off + tbl.targets.len * 4 > code.len) return error.WrongAllocation;
        for (tbl.targets, 0..) |t_idx, e| {
            const off = mem.readInt(i32, code[tbl.new_table_off + e * 4 ..][0..4], .little);
            const target = @as(i64, tbl.new_table_off) + off;
            if (target < 0 or target >= exec.len or !boundaries[@intCast(target)]) return error.WrongAllocation;
            if (target != live[t_idx].new_off) return error.WrongAllocation;
        }
    }
}

/// When a shrink-wrapped fast-return block immediately follows the deferred slow prologue,
/// swap `[pro_idx .. fast_idx)` and `[fast_idx .. fast_end_idx)` so block 0 falls straight into
/// the fast return (zero taken branches) and the deferred prologue falls straight into the slow body.
fn swapFastReturnBeforePrologue(
    scratch: Allocator,
    items: []Inst,
    swap: FastReturnSwap,
    landing_calls: []u32,
    landing_pads: []u32,
    tables: []DecodedTable,
) Allocator.Error!bool {
    var pro_i: usize = NONE;
    var fast_i: usize = NONE;
    var fast_end_i: usize = items.len;
    for (items, 0..) |it, i| {
        if (it.old_off == swap.pro_off) pro_i = i;
        if (it.old_off == swap.fast_off) fast_i = i;
        if (it.old_off == swap.fast_end) {
            fast_end_i = i;
            break;
        }
    }
    if (pro_i == NONE or fast_i == NONE or pro_i >= fast_i or fast_i >= fast_end_i) return false;
    if (!isUnconditionalTerm(&items[fast_i - 1]) or !isUnconditionalTerm(&items[fast_end_i - 1])) return false;

    const reordered = try scratch.alloc(Inst, items.len);
    const old_to_new = try scratch.alloc(u32, items.len);
    var out: usize = 0;
    for (0..pro_i) |k| {
        old_to_new[k] = @intCast(out);
        reordered[out] = items[k];
        out += 1;
    }
    for (fast_i..fast_end_i) |k| {
        old_to_new[k] = @intCast(out);
        reordered[out] = items[k];
        out += 1;
    }
    for (pro_i..fast_i) |k| {
        old_to_new[k] = @intCast(out);
        reordered[out] = items[k];
        out += 1;
    }
    for (fast_end_i..items.len) |k| {
        old_to_new[k] = @intCast(out);
        reordered[out] = items[k];
        out += 1;
    }
    assert(out == items.len);
    for (reordered) |*it| {
        if (it.kind == .jmp or it.kind == .jcc) it.target_idx = old_to_new[it.target_idx];
    }
    for (landing_calls) |*c| c.* = old_to_new[c.*];
    for (landing_pads) |*p| p.* = old_to_new[p.*];
    for (tables) |*tbl| {
        tbl.lea_idx = old_to_new[tbl.lea_idx];
        tbl.jmp_idx = old_to_new[tbl.jmp_idx];
        for (tbl.targets) |*t| t.* = old_to_new[t.*];
    }
    @memcpy(items, reordered);
    return true;
}

pub fn optimize(
    scratch: Allocator,
    out_alloc: Allocator,
    code: *ArrayListUnmanaged(u8),
    cpu: CpuFeatures,
    rounding: Rounding,
    patches: Patches,
) x86.CodegenError!void {
    if (code.items.len < 2) return;
    const original = try scratch.dupe(u8, code.items);
    const landing_calls = try scratch.alloc(u32, patches.landings.len);
    const landing_pads = try scratch.alloc(u32, patches.landings.len);
    const tables = try scratch.alloc(DecodedTable, patches.jump_tables.len);
    const items = try decodeStream(scratch, original, patches, landing_calls, landing_pads, tables) orelse return;
    if (items.len < 2) return;

    var reordered_code = false;
    if (patches.fast_return_swap) |swap| {
        if (try swapFastReturnBeforePrologue(scratch, items, swap, landing_calls, landing_pads, tables)) {
            reordered_code = true;
        }
    }
    const incoming = try scratch.alloc(u32, items.len);
    controlFlow(items, landing_pads, tables, incoming);
    instructionPass(items, landing_pads, tables, incoming, cpu, rounding);
    try rspStoreForwardPass(scratch, items, landing_pads, tables, incoming);
    try deadSpillStorePass(scratch, items, landing_pads, tables, incoming, patches.spill_start, patches.spill_end);
    try redundantZeroAndCopyPass(scratch, items, landing_pads, tables, incoming);
    deadMovePass(items, landing_pads, tables, incoming, patches.win);
    foldByteExtractPass(items, landing_pads, tables, incoming, patches.win);
    combineLeaPass(items, landing_pads, tables, incoming, patches.win);
    foldLeaAndSpillLoadPass(items, landing_pads, tables, incoming, patches.win);
    setccFlagReusePass(items, landing_pads, tables, incoming, patches.win);
    try redundantTestPass(scratch, items, landing_pads, tables, incoming);
    rmwMemAluPass(items, landing_pads, tables, incoming, patches.win);
    try redundantCmpPass(scratch, items, landing_pads, tables, incoming);
    compactZeroMovPass(items, landing_pads, tables, incoming);
    hoistBranchPrefixPass(items, landing_pads, tables, incoming);
    var outlined = reordered_code;
    var live = try outlineColdBlocks(scratch, items, landing_calls, landing_pads, tables, incoming, &outlined);
    // Run a final control-flow cleanup in case instruction deletion or outlining exposed a fallthrough jump.
    controlFlow(live, landing_pads, tables, incoming[0..live.len]);
    if (patches.split_cold != null) {
        live = try sinkDecoupledColdChunks(scratch, live, landing_calls, landing_pads, tables, &outlined);
    }

    const split_idx = if (patches.split_cold != null)
        findColdSplitIdx(live, landing_calls, landing_pads, tables)
    else
        NONE;
    const sizes = try layoutAndRelax(live, tables, split_idx, patches.align_loops);
    try emitBytes(out_alloc, code, original, live, tables, sizes);
    if (patches.split_cold) |split| {
        split.offset = 0;
        split.branches.clearRetainingCapacity();
        if (split_idx != NONE) {
            const split_off = live[split_idx].new_off;
            assert(split_off > 0);
            assert(split_off < sizes.code_total);
            assert(sizes.code_total == sizes.total);
            split.offset = split_off;
            for (live, 0..) |it, i| {
                if (it.dead or (it.kind != .jmp and it.kind != .jcc)) continue;
                if ((i < split_idx) == (it.target_idx < split_idx)) continue;
                assert(!it.is_short);
                const disp_off = it.new_off + (if (it.kind == .jmp) @as(u32, 1) else 2);
                const target_off = live[it.target_idx].new_off;
                assert((disp_off < split_off) != (target_off < split_off));
                try split.branches.append(out_alloc, .{ .disp_off = disp_off, .target_off = target_off });
            }
        }
    }

    for (live) |it| {
        if (!it.dead and it.ref_idx != NONE) {
            setRefWordIdx(&patches.refs[it.ref_idx], it.new_off + it.ref_delta);
        }
    }
    for (patches.landings, landing_calls, landing_pads) |*l, call_i, pad_i| {
        l.returns = live[call_i].new_off + live[call_i].currentLen();
        l.pad = live[pad_i].new_off;
    }
    if (outlined) {
        mem.sort(image.Relocation, patches.refs, {}, struct {
            fn lessThan(_: void, lhs: image.Relocation, rhs: image.Relocation) bool {
                return refWordIdx(lhs) < refWordIdx(rhs);
            }
        }.lessThan);
        mem.sort(common.Landing, patches.landings, {}, struct {
            fn lessThan(_: void, lhs: common.Landing, rhs: common.Landing) bool {
                return lhs.returns < rhs.returns;
            }
        }.lessThan);
    }
    if (check.on) try verifyRewritten(scratch, code.items, sizes.code_total, patches, live, tables);
}

test "x86 peephole threads jumps, deletes fallthroughs, relaxes rel8, and aligns loop headers" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var code: ArrayListUnmanaged(u8) = .empty;
    defer code.deinit(a);
    // Prologue: xor eax, eax; jmp +0 (fallthrough to loop header)
    try code.appendSlice(a, &.{ 0x31, 0xc0, 0xe9, 0x00, 0x00, 0x00, 0x00 });
    // Loop header: cmp rdi, 0; je +5 (to exit jmp); jmp +5 (to body); exit_jmp: jmp +8 (to ret)
    try code.appendSlice(a, &.{ 0x48, 0x83, 0xff, 0x00 }); // cmp rdi, 0
    try code.appendSlice(a, &.{ 0x0f, 0x84, 0x05, 0x00, 0x00, 0x00 }); // je exit_jmp
    try code.appendSlice(a, &.{ 0xe9, 0x05, 0x00, 0x00, 0x00 }); // jmp body
    try code.appendSlice(a, &.{ 0xe9, 0x0d, 0x00, 0x00, 0x00 }); // exit_jmp: jmp ret
    // Body: add rax, rdi; sub rdi, 1; jmp loop_header (-27)
    try code.appendSlice(a, &.{ 0x48, 0x01, 0xf8 }); // add rax, rdi
    try code.appendSlice(a, &.{ 0x48, 0x83, 0xef, 0x01 }); // sub rdi, 1
    try code.appendSlice(a, &.{ 0xe9, 0xe0, 0xff, 0xff, 0xff }); // jmp loop_header (7 - 39 = -32)
    // Fix exact backward offset to loop header (offset 7): end of jmp is 39, 7 - 39 = -32 = 0xffffffe0.
    // Fix exit_jmp offset: end of exit_jmp is 27, ret is at 39 -> 39 - 27 = 12.
    code.items[23] = 12;
    try code.append(a, 0xc3); // ret

    try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
    // Expect `test rdi, rdi` (`48 85 ff`) at a 16-byte aligned offset!
    const test_off = mem.find(u8, code.items, "\x48\x85\xff").?;
    try testing.expectEqual(@as(usize, 0), test_off % 16);
    // Expect 2-byte short `je rel8` (`74`) and 2-byte short `jmp rel8` (`eb`), no rel32 `e9`!
    try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\xe9"));
    try testing.expect(mem.find(u8, code.items, "\x74") != null);
    try testing.expect(mem.find(u8, code.items, "\xeb") != null);

    if (comptime @import("builtin").cpu.arch == .x86_64) {
        var m = image.CompiledModule{};
        defer m.deinit(a);
        try m.bytes.appendSlice(a, code.items);
        m.code_len = @intCast(code.items.len);
        try m.fn_byte_offsets.append(a, 0);
        try m.fn_byte_lens.append(a, @intCast(code.items.len));
        try m.fn_frame_sizes.append(a, 0);
        var loaded = try jit.JitArena.load(a, &m);
        defer loaded.deinit();
        const run = try loaded.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
        try testing.expectEqual(@as(u64, 0), run(0));
        try testing.expectEqual(@as(u64, 55), run(10));
        try testing.expectEqual(@as(u64, 5050), run(100));
    }
}

test "x86 peephole forwards stack store-reload, removes identity moves, and contracts FMA3 only when allowed" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Identity move + stack store-reload forwarding.
    var code: ArrayListUnmanaged(u8) = .empty;
    defer code.deinit(a);
    try code.appendSlice(a, &.{ 0x48, 0x89, 0xc0 }); // mov rax, rax (deleted)
    try code.appendSlice(a, &.{ 0x48, 0x89, 0x3c, 0x24 }); // mov [rsp], rdi
    try code.appendSlice(a, &.{ 0x48, 0x8b, 0x04, 0x24 }); // mov rax, [rsp] -> mov rax, rdi
    try code.appendSlice(a, &.{ 0x48, 0x89, 0x04, 0x24 }); // mov [rsp], rax
    try code.appendSlice(a, &.{ 0x48, 0x8b, 0x04, 0x24 }); // mov rax, [rsp] (deleted)
    try code.append(a, 0xc3);
    try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
    try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x8b"));
    try testing.expect(mem.find(u8, code.items, "\x48\x89\xf8") != null); // mov rax, rdi

    // 2. FMA3 contraction: `mulsd xmm0, xmm1; addsd xmm0, xmm2; ret`
    //    Strict mode must preserve double rounding; contract mode with cpu.fma emits `vfmadd213sd xmm0, xmm1, xmm2`.
    const fma_seq = [_]u8{
        0xf2, 0x0f, 0x59, 0xc1, // mulsd xmm0, xmm1
        0xf2, 0x0f, 0x58, 0xc2, // addsd xmm0, xmm2
        0xc3, // ret
    };
    var strict_code: ArrayListUnmanaged(u8) = .empty;
    defer strict_code.deinit(a);
    try strict_code.appendSlice(a, &fma_seq);
    try optimize(arena.allocator(), a, &strict_code, .{ .fma = true }, .strict, .{});
    try testing.expectEqualSlices(u8, &fma_seq, strict_code.items);

    var contract_code: ArrayListUnmanaged(u8) = .empty;
    defer contract_code.deinit(a);
    try contract_code.appendSlice(a, &fma_seq);
    try optimize(arena.allocator(), a, &contract_code, .{ .fma = true }, .contract, .{});
    // vfmadd213sd xmm0, xmm1, xmm2 = c4 e2 f1 a9 c2; ret = c3
    try testing.expectEqualSlices(u8, &.{ 0xc4, 0xe2, 0xf1, 0xa9, 0xc2, 0xc3 }, contract_code.items);

    if (comptime @import("builtin").cpu.arch == .x86_64) {
        if (CpuFeatures.native().fma) {
            const x: f64 = 1.0 + 0x1p-27;
            const y: f64 = 1.0 - 0x1p-27;
            const z: f64 = -1.0;
            // Strict double rounding loses -2^-54; contracted FMA3 preserves exact -2^-54.
            for ([_]struct { bytes: []const u8, expected: f64 }{
                .{ .bytes = strict_code.items, .expected = 0.0 },
                .{ .bytes = contract_code.items, .expected = -0x1p-54 },
            }) |case| {
                var m = image.CompiledModule{};
                defer m.deinit(a);
                try m.bytes.appendSlice(a, case.bytes);
                m.code_len = @intCast(case.bytes.len);
                try m.fn_byte_offsets.append(a, 0);
                try m.fn_byte_lens.append(a, @intCast(case.bytes.len));
                try m.fn_frame_sizes.append(a, 0);
                var loaded = try jit.JitArena.load(a, &m);
                defer loaded.deinit();
                const run = try loaded.getFn(*const fn (f64, f64, f64) callconv(.{ .x86_64_sysv = .{} }) f64, 0);
                try testing.expectEqual(@as(u64, @bitCast(case.expected)), @as(u64, @bitCast(run(x, y, z))));
            }
        }
    }
}

test "x86 peephole respects FMA3 liveness/self-add guards, branch inversion, relocations, and long branches" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. FMA3 negative guard: `mulsd xmm1, xmm2; addsd xmm0, xmm1; addsd xmm0, xmm1; ret`
    //    xmm1 is still live after the first addsd, so it MUST NOT fuse into vfmadd231sd!
    {
        const seq = [_]u8{
            0xf2, 0x0f, 0x59, 0xca, // mulsd xmm1, xmm2
            0xf2, 0x0f, 0x58, 0xc1, // addsd xmm0, xmm1
            0xf2, 0x0f, 0x58, 0xc1, // addsd xmm0, xmm1 (reads xmm1!)
            0xc3,
        };
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &seq);
        try optimize(arena.allocator(), a, &code, .{ .fma = true }, .contract, .{});
        try testing.expectEqualSlices(u8, &seq, code.items);
    }

    // 2. FMA3 negative guard: `mulsd xmm0, xmm1; addsd xmm0, xmm0; ret` (self-add of product) MUST NOT fuse.
    {
        const seq = [_]u8{
            0xf2, 0x0f, 0x59, 0xc1, // mulsd xmm0, xmm1
            0xf2, 0x0f, 0x58, 0xc0, // addsd xmm0, xmm0
            0xc3,
        };
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &seq);
        try optimize(arena.allocator(), a, &code, .{ .fma = true }, .contract, .{});
        try testing.expectEqualSlices(u8, &seq, code.items);
    }

    // 3. FMA3 vfmadd231sd / vfnmadd231sd / vfmsub213sd when temporary dies at ret (xmm2 is volatile and never
    //    returned).
    {
        var add231: ArrayListUnmanaged(u8) = .empty;
        defer add231.deinit(a);
        // mulsd xmm2, xmm3; addsd xmm0, xmm2; ret -> vfmadd231sd xmm0, xmm2, xmm3; ret
        try add231.appendSlice(a, &.{ 0xf2, 0x0f, 0x59, 0xd3, 0xf2, 0x0f, 0x58, 0xc2, 0xc3 });
        try optimize(arena.allocator(), a, &add231, .{ .fma = true }, .contract, .{});
        try testing.expectEqualSlices(u8, &.{ 0xc4, 0xe2, 0xe9, 0xb9, 0xc3, 0xc3 }, add231.items);

        var sub231: ArrayListUnmanaged(u8) = .empty;
        defer sub231.deinit(a);
        // mulsd xmm2, xmm3; subsd xmm0, xmm2; ret -> vfnmadd231sd xmm0, xmm2, xmm3; ret
        try sub231.appendSlice(a, &.{ 0xf2, 0x0f, 0x59, 0xd3, 0xf2, 0x0f, 0x5c, 0xc2, 0xc3 });
        try optimize(arena.allocator(), a, &sub231, .{ .fma = true }, .contract, .{});
        try testing.expectEqualSlices(u8, &.{ 0xc4, 0xe2, 0xe9, 0xbd, 0xc3, 0xc3 }, sub231.items);

        // Negative guard: xmm1 may be live at ret (SysV float pair return) and MUST NOT contract.
        const pair_ret_seq = [_]u8{ 0xf2, 0x0f, 0x59, 0xca, 0xf2, 0x0f, 0x58, 0xc1, 0xc3 };
        var pair_ret: ArrayListUnmanaged(u8) = .empty;
        defer pair_ret.deinit(a);
        try pair_ret.appendSlice(a, &pair_ret_seq);
        try optimize(arena.allocator(), a, &pair_ret, .{ .fma = true }, .contract, .{});
        try testing.expectEqualSlices(u8, &pair_ret_seq, pair_ret.items);

        // Negative guard: partial legacy scalar write (`cvtsi2ss xmm2, rax`) preserves bits 32..63 and MUST NOT kill
        // xmm2.
        const partial_seq = [_]u8{
            0xf2, 0x0f, 0x59, 0xd3, // mulsd xmm2, xmm3
            0xf2, 0x0f, 0x58, 0xc2, // addsd xmm0, xmm2
            0xf3, 0x48, 0x0f, 0x2a, 0xd0, // cvtsi2ss xmm2, rax
            0x66, 0x48, 0x0f, 0x7e, 0xd0, // movq rax, xmm2
            0xc3,
        };
        var partial: ArrayListUnmanaged(u8) = .empty;
        defer partial.deinit(a);
        try partial.appendSlice(a, &partial_seq);
        try optimize(arena.allocator(), a, &partial, .{ .fma = true }, .contract, .{});
        try testing.expectEqualSlices(u8, &partial_seq, partial.items);

        // Negative guard: atomic `xchg [rsp+8], rax` MUST NOT forward into following `mov rax, [rsp+8]`.
        const xchg_seq = [_]u8{
            0x48, 0x87, 0x44, 0x24, 0x08, // xchg [rsp+8], rax
            0x48, 0x8b, 0x44, 0x24, 0x08, // mov rax, [rsp+8]
            0xc3,
        };
        var xchg_code: ArrayListUnmanaged(u8) = .empty;
        defer xchg_code.deinit(a);
        try xchg_code.appendSlice(a, &xchg_seq);
        try optimize(arena.allocator(), a, &xchg_code, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, &xchg_seq, xchg_code.items);

        var fmsub213: ArrayListUnmanaged(u8) = .empty;
        defer fmsub213.deinit(a);
        // mulsd xmm0, xmm1; subsd xmm0, xmm2; ret -> vfmsub213sd xmm0, xmm1, xmm2; ret
        try fmsub213.appendSlice(a, &.{ 0xf2, 0x0f, 0x59, 0xc1, 0xf2, 0x0f, 0x5c, 0xc2, 0xc3 });
        try optimize(arena.allocator(), a, &fmsub213, .{ .fma = true }, .contract, .{});
        try testing.expectEqualSlices(u8, &.{ 0xc4, 0xe2, 0xf1, 0xab, 0xc2, 0xc3 }, fmsub213.items);

        var f32_fma: ArrayListUnmanaged(u8) = .empty;
        defer f32_fma.deinit(a);
        // mulss xmm0, xmm1; addss xmm0, xmm2; ret -> vfmadd213ss xmm0, xmm1, xmm2; ret
        try f32_fma.appendSlice(a, &.{ 0xf3, 0x0f, 0x59, 0xc1, 0xf3, 0x0f, 0x58, 0xc2, 0xc3 });
        try optimize(arena.allocator(), a, &f32_fma, .{ .fma = true }, .contract, .{});
        try testing.expectEqualSlices(u8, &.{ 0xc4, 0xe2, 0x71, 0xa9, 0xc2, 0xc3 }, f32_fma.items);
    }

    // 4. Relocations (tail-call `jmp rel32`, RIP-rel `lea`, 26-byte thread-local NOP run) and landing pads stay intact.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &.{ 0x48, 0x89, 0xc0 }); // mov rax, rax (deleted: shifts everything by -3)
        try code.appendSlice(a, &.{ 0xe8, 0x00, 0x00, 0x00, 0x00 }); // call rel32 (at 3, ref at 4, returns at 8)
        try code.appendSlice(a, &.{ 0x48, 0x8d, 0x05, 0x00, 0x00, 0x00, 0x00 }); // lea rax, [rip+0] (at 8, ref at 11)
        const tls_off: u32 = @intCast(code.items.len); // 15
        try code.appendNTimes(a, 0x90, image.thread_site); // 26-byte thread site (15..41)
        const pad_off: u32 = @intCast(code.items.len); // 41
        try code.appendSlice(a, &.{ 0xe9, 0x00, 0x00, 0x00, 0x00 }); // tail-call jmp rel32 (at 41, ref at 42)
        var refs = [_]image.Relocation{
            .{ .call = .{ .word_idx = 4, .callee = 1 } },
            .{ .global = .{ .word_idx = 11, .target = .{ .global = 0 }, .rd = 0 } },
            .{ .global = .{ .word_idx = tls_off, .target = .{ .thread = 0 }, .rd = 0 } },
            .{ .call = .{ .word_idx = pad_off + 1, .callee = 2 } },
        };
        var landings = [_]common.Landing{
            .{ .returns = 8, .pad = pad_off, .catches = false },
        };
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .refs = &refs, .landings = &landings });
        // Deleting the 3-byte self-move shifts every relocation and landing pad by exactly -3.
        try testing.expectEqual(@as(u32, 1), refs[0].call.word_idx);
        try testing.expectEqual(@as(u32, 8), refs[1].global.word_idx);
        try testing.expectEqual(@as(u32, tls_off - 3), refs[2].global.word_idx);
        try testing.expectEqual(@as(u32, pad_off - 3 + 1), refs[3].call.word_idx);
        try testing.expectEqual(@as(u32, 5), landings[0].returns);
        try testing.expectEqual(@as(u32, pad_off - 3), landings[0].pad);
        // Tail-call `jmp rel32` must remain `e9` (5 bytes), never shrunk to `eb`.
        try testing.expectEqual(@as(u8, 0xe9), code.items[pad_off - 3]);
    }

    // 5. Cascading relaxation across >16 nested branches settles cleanly without stale offsets.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        // 18 forward conditional branches, each followed by 62 bytes of filler (15 * 4 + 2 = 62).
        // Branches 0..16 jump past the next stage (initial short disp = 62 + 2 + 62 = 126 <= 127),
        // while branch 17 spans 130 bytes (>127), forcing an 18-step backward widening cascade.
        const n_br: usize = 18;
        var br_pos: [n_br]usize = undefined;
        for (0..n_br) |k| {
            br_pos[k] = code.items.len;
            try code.appendSlice(a, &.{ 0x0f, 0x84, 0, 0, 0, 0 });
            for (0..15) |_| try code.appendSlice(a, &.{ 0x48, 0x83, 0xc0, 0x01 });
            try code.appendSlice(a, &.{ 0x31, 0xc0 });
        }
        const penult_end = code.items.len;
        // Extra 68 bytes after stage 17 so branch 17 starts at 62 + 68 = 130 > 127 in short layout.
        for (0..17) |_| try code.appendSlice(a, &.{ 0x48, 0x83, 0xc0, 0x01 });
        const end_off = code.items.len;
        try code.append(a, 0xc3);
        for (0..n_br) |k| {
            const target = if (k + 2 < n_br) br_pos[k + 2] else if (k + 2 == n_br) penult_end else end_off;
            const rel: i32 = @intCast(@as(i64, @intCast(target)) - @as(i64, @intCast(br_pos[k] + 6)));
            mem.writeInt(i32, code.items[br_pos[k] + 2 ..][0..4], rel, .little);
        }
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        // Every cascading branch widened to 6-byte `0f 84 rel32` cleanly.
        try testing.expectEqual(@as(usize, n_br), mem.count(u8, code.items, "\x0f\x84"));
    }
}

test "x86 peephole contracts 3-operand VEX-128 scalar FP into FMA3 with liveness and aliasing guards" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. VEX-128 213 forms (matching upper-lane provenance):
    //    vmulsd xmm0, xmm0, xmm1; vaddsd xmm0, xmm0, xmm2; ret -> vfmadd213sd xmm0, xmm1, xmm2; ret
    //    vmulsd xmm2, xmm0, xmm1; vsubsd xmm0, xmm2, xmm3; ret -> vfmsub213sd xmm0, xmm1, xmm3; ret
    //    vmulss xmm0, xmm0, xmm1; vsubss xmm0, xmm0, xmm2; ret -> vfmsub213ss xmm0, xmm1, xmm2; ret
    const vex_cases = [_]struct { input: []const u8, expected: []const u8 }{
        .{
            .input = &.{ 0xc4, 0xe1, 0x7b, 0x59, 0xc1, 0xc4, 0xe1, 0x7b, 0x58, 0xc2, 0xc3 },
            .expected = &.{ 0xc4, 0xe2, 0xf1, 0xa9, 0xc2, 0xc3 },
        },
        .{
            .input = &.{ 0xc4, 0xe1, 0x7b, 0x59, 0xd1, 0xc4, 0xe1, 0x6b, 0x5c, 0xc3, 0xc3 },
            .expected = &.{ 0xc4, 0xe2, 0xf1, 0xab, 0xc3, 0xc3 },
        },
        .{
            .input = &.{ 0xc4, 0xe1, 0x7a, 0x59, 0xc1, 0xc4, 0xe1, 0x7a, 0x5c, 0xc2, 0xc3 },
            .expected = &.{ 0xc4, 0xe2, 0x71, 0xab, 0xc2, 0xc3 },
        },
        // 2. VEX-128 231 forms with dead volatile temp xmm2 (upper lane comes from xmm0):
        //    vmulsd xmm2, xmm1, xmm3; vaddsd xmm0, xmm0, xmm2; ret -> vfmadd231sd xmm0, xmm1, xmm3; ret
        //    vmulsd xmm2, xmm1, xmm3; vsubsd xmm0, xmm0, xmm2; ret -> vfnmadd231sd xmm0, xmm1, xmm3; ret
        //    vmulsd xmm2, xmm0, xmm3; vsubsd xmm0, xmm2, xmm0; ret -> vfmsub231sd xmm0, xmm0, xmm3; ret
        .{
            .input = &.{ 0xc4, 0xe1, 0x73, 0x59, 0xd3, 0xc4, 0xe1, 0x7b, 0x58, 0xc2, 0xc3 },
            .expected = &.{ 0xc4, 0xe2, 0xf1, 0xb9, 0xc3, 0xc3 },
        },
        .{
            .input = &.{ 0xc4, 0xe1, 0x73, 0x59, 0xd3, 0xc4, 0xe1, 0x7b, 0x5c, 0xc2, 0xc3 },
            .expected = &.{ 0xc4, 0xe2, 0xf1, 0xbd, 0xc3, 0xc3 },
        },
        .{
            .input = &.{ 0xc4, 0xe1, 0x7b, 0x59, 0xd3, 0xc4, 0xe1, 0x6b, 0x5c, 0xc0, 0xc3 },
            .expected = &.{ 0xc4, 0xe2, 0xf9, 0xbb, 0xc3, 0xc3 },
        },
        // 2-byte VEX (`0xC5`) 213 and 231 forms (including high dst/vvvv in 0xC5):
        //    vmulsd xmm0, xmm0, xmm1; vaddsd xmm0, xmm0, xmm2; ret -> vfmadd213sd xmm0, xmm1, xmm2; ret
        //    vmulsd xmm2, xmm0, xmm1; vsubsd xmm0, xmm2, xmm3; ret -> vfmsub213sd xmm0, xmm1, xmm3; ret
        //    vmulss xmm0, xmm0, xmm1; vsubss xmm0, xmm0, xmm2; ret -> vfmsub213ss xmm0, xmm1, xmm2; ret
        //    vmulsd xmm2, xmm1, xmm3; vaddsd xmm0, xmm0, xmm2; ret -> vfmadd231sd xmm0, xmm1, xmm3; ret
        //    vmulsd xmm2, xmm1, xmm3; vsubsd xmm0, xmm0, xmm2; ret -> vfnmadd231sd xmm0, xmm1, xmm3; ret
        //    vmulsd xmm9, xmm9, xmm1; vaddsd xmm9, xmm9, xmm2; ret -> vfmadd213sd xmm9, xmm1, xmm2; ret
        .{
            .input = &.{ 0xc5, 0xfb, 0x59, 0xc1, 0xc5, 0xfb, 0x58, 0xc2, 0xc3 },
            .expected = &.{ 0xc4, 0xe2, 0xf1, 0xa9, 0xc2, 0xc3 },
        },
        .{
            .input = &.{ 0xc5, 0xfb, 0x59, 0xd1, 0xc5, 0xeb, 0x5c, 0xc3, 0xc3 },
            .expected = &.{ 0xc4, 0xe2, 0xf1, 0xab, 0xc3, 0xc3 },
        },
        .{
            .input = &.{ 0xc5, 0xfa, 0x59, 0xc1, 0xc5, 0xfa, 0x5c, 0xc2, 0xc3 },
            .expected = &.{ 0xc4, 0xe2, 0x71, 0xab, 0xc2, 0xc3 },
        },
        .{
            .input = &.{ 0xc5, 0xf3, 0x59, 0xd3, 0xc5, 0xfb, 0x58, 0xc2, 0xc3 },
            .expected = &.{ 0xc4, 0xe2, 0xf1, 0xb9, 0xc3, 0xc3 },
        },
        .{
            .input = &.{ 0xc5, 0xf3, 0x59, 0xd3, 0xc5, 0xfb, 0x5c, 0xc2, 0xc3 },
            .expected = &.{ 0xc4, 0xe2, 0xf1, 0xbd, 0xc3, 0xc3 },
        },
        .{
            .input = &.{ 0xc5, 0x33, 0x59, 0xc9, 0xc5, 0x33, 0x58, 0xca, 0xc3 },
            .expected = &.{ 0xc4, 0x62, 0xf1, 0xa9, 0xca, 0xc3 },
        },
        // Mixed C4/C5 and C5/C4 FMA3 contraction across high rm (`xmm8`):
        //    vmulsd xmm0, xmm0, xmm8 (C4); vaddsd xmm0, xmm0, xmm2 (C5) -> vfmadd213sd xmm0, xmm8, xmm2
        //    vmulsd xmm0, xmm0, xmm1 (C5); vaddsd xmm0, xmm0, xmm8 (C4) -> vfmadd213sd xmm0, xmm1, xmm8
        .{
            .input = &.{ 0xc4, 0xc1, 0x7b, 0x59, 0xc0, 0xc5, 0xfb, 0x58, 0xc2, 0xc3 },
            .expected = &.{ 0xc4, 0xe2, 0xb9, 0xa9, 0xc2, 0xc3 },
        },
        .{
            .input = &.{ 0xc5, 0xfb, 0x59, 0xc1, 0xc4, 0xc1, 0x7b, 0x58, 0xc0, 0xc3 },
            .expected = &.{ 0xc4, 0xc2, 0xf1, 0xa9, 0xc0, 0xc3 },
        },
        // 2-byte VEX overwrite kills dead temp xmm2 (`vaddsd xmm2, xmm3, xmm4` after `vaddsd xmm0, xmm0, xmm2`).
        .{
            .input = &.{
                0xc5, 0xf3, 0x59, 0xd3, // vmulsd xmm2, xmm1, xmm3
                0xc5, 0xfb, 0x58, 0xc2, // vaddsd xmm0, xmm0, xmm2
                0xc5, 0xe3, 0x58, 0xd4, // vaddsd xmm2, xmm3, xmm4 (kills xmm2)
                0xc3,
            },
            .expected = &.{
                0xc4, 0xe2, 0xf1, 0xb9, 0xc3, // vfmadd231sd xmm0, xmm1, xmm3
                0xc5, 0xe3, 0x58, 0xd4, // vaddsd xmm2, xmm3, xmm4
                0xc3,
            },
        },
    };
    for (vex_cases) |case| {
        var strict_buf: ArrayListUnmanaged(u8) = .empty;
        defer strict_buf.deinit(a);
        try strict_buf.appendSlice(a, case.input);
        try optimize(arena.allocator(), a, &strict_buf, .{ .avx = true, .fma = true }, .strict, .{});
        try testing.expectEqualSlices(u8, case.input, strict_buf.items);

        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, case.input);
        try optimize(arena.allocator(), a, &buf, .{ .avx = true, .fma = true }, .contract, .{});
        try testing.expectEqualSlices(u8, case.expected, buf.items);
    }

    // 3. Negative guards: (a) 4 distinct regs: vmulsd xmm0, xmm2, xmm3; vaddsd xmm0, xmm0, xmm4; ret (no single FMA3
    //    without clobber). (b) Self-add of product: vmulsd xmm0, xmm0, xmm1; vaddsd xmm0, xmm0, xmm0; ret. (c)
    //    Upper-lane provenance mismatch: vmulsd xmm0, xmm1, xmm0; vsubsd xmm0, xmm2, xmm0; ret (upper lane from xmm2).
    //    (d) Upper-lane provenance mismatch: vmulsd xmm2, xmm1, xmm3; vsubsd xmm0, xmm2, xmm0; ret (upper lane from
    //    xmm1). (e) Partial VEX write `vcvtsi2ss xmm2, xmm2, rax` must NOT kill xmm2.
    const no_fuse = [_][]const u8{
        &.{ 0xc4, 0xe1, 0x6b, 0x59, 0xc3, 0xc4, 0xe1, 0x7b, 0x58, 0xc4, 0xc3 },
        &.{ 0xc4, 0xe1, 0x7b, 0x59, 0xc1, 0xc4, 0xe1, 0x7b, 0x58, 0xc0, 0xc3 },
        &.{ 0xc4, 0xe1, 0x73, 0x59, 0xc0, 0xc4, 0xe1, 0x6b, 0x5c, 0xc0, 0xc3 },
        &.{ 0xc4, 0xe1, 0x73, 0x59, 0xd3, 0xc4, 0xe1, 0x6b, 0x5c, 0xc0, 0xc3 },
        &.{
            0xc4, 0xe1, 0x73, 0x59, 0xd3, // vmulsd xmm2, xmm1, xmm3
            0xc4, 0xe1, 0x7b, 0x58, 0xc2, // vaddsd xmm0, xmm0, xmm2
            0xc4, 0xe1, 0xea, 0x2a, 0xd0, // vcvtsi2ss xmm2, xmm2, rax
            0xc4, 0xe1, 0xf9, 0x7e, 0xd0, // vmovq rax, xmm2
            0xc3,
        },
        // 2-byte VEX self-add of product must NOT fuse.
        &.{ 0xc5, 0xfb, 0x59, 0xc1, 0xc5, 0xfb, 0x58, 0xc0, 0xc3 },
        // 2-byte VEX.128 self-move (`vmovdqa xmm4, xmm4`) clears upper YMM bits and MUST be preserved.
        &.{ 0xc5, 0xf9, 0x6f, 0xe4, 0xc3 },
        // Legacy SSE `mulsd; addsd` preserves bits 128..255 of ymm0; must NOT contract before `vmovups [rdi], ymm0`.
        &.{
            0xf2, 0x0f, 0x59, 0xc1, // mulsd xmm0, xmm1
            0xf2, 0x0f, 0x58, 0xc2, // addsd xmm0, xmm2
            0xc4, 0xe1, 0x7c, 0x11, 0x07, // vmovups [rdi], ymm0
            0xc3,
        },
        // Eliminating VEX `vmulsd xmm2, ...` would lose its upper-YMM zeroing when followed by legacy `movaps` + `vmovups
        // ymm2`.
        &.{
            0xc4, 0xe1, 0x73, 0x59, 0xd3, // vmulsd xmm2, xmm1, xmm3
            0xc4, 0xe1, 0x7b, 0x58, 0xc2, // vaddsd xmm0, xmm0, xmm2
            0x0f, 0x28, 0xd3, // movaps xmm2, xmm3 (preserves bits 128..255!)
            0xc4, 0xe1, 0x7c, 0x11, 0x17, // vmovups [rdi], ymm2
            0xc3,
        },
        // Same upper-YMM zeroing guard for a 2-byte VEX (`0xC5`) multiply + 3-byte VEX (`0xC4`) add.
        &.{
            0xc5, 0xf3, 0x59, 0xd3, // vmulsd xmm2, xmm1, xmm3 (C5)
            0xc4, 0xe1, 0x7b, 0x58, 0xc2, // vaddsd xmm0, xmm0, xmm2 (C4)
            0x0f, 0x28, 0xd3, // movaps xmm2, xmm3 (preserves bits 128..255!)
            0xc5, 0xfc, 0x11, 0x17, // vmovups [rdi], ymm2 (C5)
            0xc3,
        },
    };
    for (no_fuse) |seq| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, seq);
        try optimize(arena.allocator(), a, &buf, .{ .avx = true, .fma = true }, .contract, .{});
        try testing.expectEqualSlices(u8, seq, buf.items);
    }

    // 2-byte VEX.256 identity self-move (`vmovdqa ymm4, ymm4`) is a true no-op when no 512-bit ZMM is present,
    // but must be preserved when EVEX.512 exists because VEX.256 zeroes bits 256..511 of ZMM.
    {
        var ymm_self: ArrayListUnmanaged(u8) = .empty;
        defer ymm_self.deinit(a);
        try ymm_self.appendSlice(a, &.{ 0xc5, 0xfd, 0x6f, 0xe4, 0xc3 });
        try optimize(arena.allocator(), a, &ymm_self, .{ .avx = true, .avx2 = true }, .strict, .{});
        try testing.expectEqualSlices(u8, &.{0xc3}, ymm_self.items);

        const zmm_seq = [_]u8{
            0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x07, // vmovdqu64 zmm0, [rdi]
            0xc5, 0xfd, 0x6f, 0xc0, // vmovdqa ymm0, ymm0 (zeroes upper 256 bits of zmm0)
            0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x06, // vmovdqu64 [rsi], zmm0
            0xc3, // ret
        };
        var zmm_buf: ArrayListUnmanaged(u8) = .empty;
        defer zmm_buf.deinit(a);
        try zmm_buf.appendSlice(a, &zmm_seq);
        try optimize(arena.allocator(), a, &zmm_buf, .{ .avx = true, .avx2 = true, .avx512f = true }, .strict, .{});
        try testing.expectEqualSlices(u8, &zmm_seq, zmm_buf.items);
    }

    if (comptime @import("builtin").cpu.arch == .x86_64) {
        if (CpuFeatures.native().fma) {
            var buf: ArrayListUnmanaged(u8) = .empty;
            defer buf.deinit(a);
            try buf.appendSlice(a, vex_cases[0].input);
            try optimize(arena.allocator(), a, &buf, .{ .avx = true, .fma = true }, .contract, .{});
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, buf.items);
            m.code_len = @intCast(buf.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(buf.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (f64, f64, f64) callconv(.{ .x86_64_sysv = .{} }) f64, 0);
            const expected: f64 = -0x1p-54;
            try testing.expectEqual(
                @as(u64, @bitCast(expected)),
                @as(u64, @bitCast(run(1.0 + 0x1p-27, 1.0 - 0x1p-27, -1.0))),
            );
        }
    }
}

test "x86 peephole eliminates redundant zeroing across branches while respecting flags, targets, and YMM upper halves" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Loop preheader duplicate `xor esi, esi` across `cmp rsi, r8; jae exit` is eliminated.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &.{ 0x31, 0xf6 }); // xor esi, esi
        try code.appendSlice(a, &.{ 0x4c, 0x39, 0xc6 }); // cmp rsi, r8
        try code.appendSlice(a, &.{ 0x73, 0x06 }); // jae exit (+6: skips xor(2) + mov(3) + ret(1))
        try code.appendSlice(a, &.{ 0x31, 0xf6 }); // redundant xor esi, esi (eliminated)
        try code.appendSlice(a, &.{ 0x48, 0x89, 0xf0 }); // mov rax, rsi
        try code.append(a, 0xc3); // ret
        // exit:
        try code.appendSlice(a, &.{ 0x4c, 0x89, 0xc0 }); // mov rax, r8
        try code.append(a, 0xc3); // ret
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x31\xf6"));

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run_sysv = try loaded.getFn(
                *const fn (u64, u64, u64, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
                0,
            );
            try testing.expectEqual(@as(u64, 0), run_sysv(0, 99, 0, 0, 5));
            try testing.expectEqual(@as(u64, 0), run_sysv(0, 99, 0, 0, 0));
        }
    }

    // 2. Redundant `xor` after `mov r32, 0`, plus full-width `vpxor`/`pxor` deduplication.
    {
        var gpr_code: ArrayListUnmanaged(u8) = .empty;
        defer gpr_code.deinit(a);
        try gpr_code.appendSlice(a, &.{ 0xb8, 0x00, 0x00, 0x00, 0x00 }); // mov eax, 0 -> xor eax, eax (flags dead)
        try gpr_code.appendSlice(a, &.{ 0x31, 0xc0 }); // redundant xor eax, eax (deleted)
        try gpr_code.append(a, 0xc3);
        try optimize(arena.allocator(), a, &gpr_code, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, &.{ 0x31, 0xc0, 0xc3 }, gpr_code.items);

        var vex_code: ArrayListUnmanaged(u8) = .empty;
        defer vex_code.deinit(a);
        try vex_code.appendSlice(a, &.{ 0xc4, 0xe1, 0x7d, 0xef, 0xc0 }); // vpxor ymm0, ymm0, ymm0
        try vex_code.appendSlice(a, &.{ 0xc4, 0xe1, 0x79, 0xef, 0xc0 }); // redundant vpxor xmm0, xmm0, xmm0
        try vex_code.append(a, 0xc3);
        try optimize(arena.allocator(), a, &vex_code, .{ .avx = true }, .strict, .{});
        try testing.expectEqualSlices(u8, &.{ 0xc4, 0xe1, 0x7d, 0xef, 0xc0, 0xc3 }, vex_code.items);

        var sse_code: ArrayListUnmanaged(u8) = .empty;
        defer sse_code.deinit(a);
        try sse_code.appendSlice(a, &.{ 0x66, 0x0f, 0xef, 0xc0 }); // pxor xmm0, xmm0
        try sse_code.appendSlice(a, &.{ 0x66, 0x0f, 0xef, 0xc0 }); // redundant pxor xmm0, xmm0
        try sse_code.append(a, 0xc3);
        try optimize(arena.allocator(), a, &sse_code, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, &.{ 0x66, 0x0f, 0xef, 0xc0, 0xc3 }, sse_code.items);
    }

    // 3. Negative guards: live flags (direct `cmove` and across variable shift `shl rdi, cl`),
    //    incoming jump target, modified register, and legacy `pxor` followed by VEX `vpxor` clearing upper YMM.
    const keep_verbatim = [_][]const u8{
        // Flags of second `xor eax, eax` are read by `cmove rax, rsi`.
        &.{ 0x31, 0xc0, 0x48, 0x85, 0xff, 0x75, 0x06, 0x31, 0xc0, 0x48, 0x0f, 0x44, 0xc6, 0xc3 },
        // Variable shift `shl rdi, cl` leaves flags unchanged when cl == 0; second `xor` flags remain live!
        &.{ 0x31, 0xc0, 0x48, 0x85, 0xff, 0x75, 0x09, 0x31, 0xc0, 0x48, 0xd3, 0xe7, 0x48, 0x0f, 0x44, 0xc6, 0xc3 },
        // Second `xor eax, eax` is an incoming jump target (`jz target`).
        &.{ 0x31, 0xc0, 0x48, 0x85, 0xff, 0x74, 0x04, 0x48, 0x83, 0xc0, 0x01, 0x31, 0xc0, 0xc3 },
        // `rsi` modified between the two `xor esi, esi` (`add rsi, rdi`).
        &.{ 0x31, 0xf6, 0x48, 0x01, 0xfe, 0x31, 0xf6, 0xc3 },
        // Legacy `pxor xmm0, xmm0` leaves upper YMM bits unknown; `vpxor xmm0, xmm0, xmm0` clears them!
        &.{ 0x66, 0x0f, 0xef, 0xc0, 0xc4, 0xe1, 0x79, 0xef, 0xc0, 0xc3 },
    };
    for (keep_verbatim) |seq| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, seq);
        try optimize(arena.allocator(), a, &buf, .{ .avx = true }, .strict, .{});
        try testing.expectEqualSlices(u8, seq, buf.items);
    }
}

test "x86 peephole eliminates copy-backs, dead moves, and move chains with strict GPR liveness" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Copy-back `mov rax, rdi; cmp rax, rsi; jae exit; mov rdi, rax; exit: ret` drops `mov rdi, rax`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &.{ 0x48, 0x89, 0xf8 }); // mov rax, rdi
        try code.appendSlice(a, &.{ 0x48, 0x39, 0xf0 }); // cmp rax, rsi
        try code.appendSlice(a, &.{ 0x73, 0x03 }); // jae exit
        try code.appendSlice(a, &.{ 0x48, 0x89, 0xc7 }); // redundant copy-back mov rdi, rax
        try code.append(a, 0xc3); // exit: ret
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x89\xc7"));
    }

    // 2. Dead move + chain folding: `mov r8, rdi; mov r9, r8; mov rcx, rsi; mov rcx, r9; mov rax, rcx; ret`
    //    collapses all the way down to `mov rax, rdi; ret`!
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &.{ 0x49, 0x89, 0xf8 }); // mov r8, rdi
        try code.appendSlice(a, &.{ 0x4d, 0x89, 0xc1 }); // mov r9, r8
        try code.appendSlice(a, &.{ 0x48, 0x89, 0xf1 }); // dead mov rcx, rsi (overwritten next)
        try code.appendSlice(a, &.{ 0x4c, 0x89, 0xc9 }); // mov rcx, r9
        try code.appendSlice(a, &.{ 0x48, 0x89, 0xc8 }); // mov rax, rcx
        try code.appendSlice(a, &.{ 0x49, 0x89, 0xfa }); // dead volatile mov r10, rdi at ret
        try code.append(a, 0xc3); // ret
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, &.{ 0x48, 0x89, 0xf8, 0xc3 }, code.items);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 0x1234_5678_9abc_def0), run(0x1234_5678_9abc_def0, 42));
        }
    }

    // 3. Win64-compatible move chain (`mov r8, rcx; mov rax, r8; ret` -> `mov rax, rcx; ret`), JIT-tested on Win64.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &.{ 0x49, 0x89, 0xc8 }); // mov r8, rcx
        try code.appendSlice(a, &.{ 0x4c, 0x89, 0xc0 }); // mov rax, r8
        try code.append(a, 0xc3);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, &.{ 0x48, 0x89, 0xc8, 0xc3 }, code.items);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run_w64 = try loaded.getFn(*const fn (u64) callconv(.{ .x86_64_win = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 0xdead_beef_cafe_babe), run_w64(0xdead_beef_cafe_babe));
        }
    }

    // 4. Negative guards: live at `ret` (rax, rdx, rbx, rdi, rsi), live at `call`, live across branch,
    //    read before overwrite, live temp in move chain, and implicit RDX read in `lock cmpxchg16b`.
    const preserve = [_][]const u8{
        &.{ 0x4c, 0x89, 0xc0, 0xc3 }, // mov rax, r8; ret
        &.{ 0x4c, 0x89, 0xc2, 0xc3 }, // mov rdx, r8; ret
        &.{ 0x4c, 0x89, 0xc3, 0xc3 }, // mov rbx, r8; ret
        &.{ 0x4c, 0x89, 0xc7, 0xc3 }, // mov rdi, r8; ret (Win64 callee-saved)
        &.{ 0x4c, 0x89, 0xc6, 0xc3 }, // mov rsi, r8; ret (Win64 callee-saved)
        // branch before overwrite
        &.{ 0x48, 0x89, 0xf9, 0x4d, 0x85, 0xc0, 0x74, 0x03, 0x48, 0x89, 0xf1, 0x48, 0x01, 0xc8, 0xc3 },
        // rdx read by `imul rax, rdx` before live overwrite
        &.{ 0x48, 0x89, 0xfa, 0x48, 0x0f, 0xaf, 0xc2, 0x48, 0x89, 0xf2, 0xc3 },
        // rcx still live in chain (imul prevents 3-op LEA folding)
        &.{ 0x48, 0x89, 0xf9, 0x48, 0x89, 0xc8, 0x48, 0x0f, 0xaf, 0xc1, 0xc3 },
        &.{ 0x48, 0x89, 0xfa, 0xf0, 0x48, 0x0f, 0xc7, 0x0c, 0x24, 0xc3 }, // mov rdx, rdi; lock cmpxchg16b [rsp]; ret
    };
    for (preserve) |seq| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, seq);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, seq, buf.items);
    }

    // Relocated direct call preserves `mov rcx, rdi` argument setup (live at call).
    {
        const call_seq = [_]u8{ 0x48, 0x89, 0xf9, 0xe8, 0x00, 0x00, 0x00, 0x00, 0xc3 };
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, &call_seq);
        var refs = [_]image.Relocation{.{ .call = .{ .word_idx = 4, .callee = 1 } }};
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{ .refs = &refs });
        try testing.expectEqualSlices(u8, &call_seq, buf.items);
    }
}

test "x86 peephole outlines inline cold trap blocks, preserves relocations and landings, and rejects unsafe blocks" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Bounds-check loop with inline `lea [rip+data]; call panic; ud2` cold block:
    //    `jb hot_cont` must invert to `jae cold_tail`, loop header stays 16-byte aligned,
    //    hot path has zero `jmp`/`call`/`ud2`, relocations move cleanly to the tail, and SysV/Win64 JIT pass.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        // Entry: xor eax, eax; xor r10d, r10d (sum=0, i=0; r8=n, r9=limit)
        try code.appendSlice(a, &.{ 0x31, 0xc0 }); // xor eax, eax
        try code.appendSlice(a, &.{ 0x45, 0x31, 0xd2 }); // xor r10d, r10d
        const loop_off = code.items.len;
        // Loop header: cmp r10, r9; jb hot_cont
        try code.appendSlice(a, &.{ 0x4d, 0x39, 0xca }); // cmp r10, r9
        const jb_off = code.items.len;
        try code.appendSlice(a, &.{ 0x0f, 0x82, 0, 0, 0, 0 }); // jb hot_cont
        // Inline cold trap block with data + call relocations:
        const lea_off = code.items.len;
        try code.appendSlice(a, &.{ 0x48, 0x8d, 0x3d, 0, 0, 0, 0 }); // lea rdi, [rip+0]
        const call_off = code.items.len;
        try code.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0 }); // call panic
        try code.appendSlice(a, &.{ 0x0f, 0x0b }); // ud2
        // Hot continuation:
        const hot_off = code.items.len;
        try code.appendSlice(a, &.{ 0x4c, 0x01, 0xd0 }); // add rax, r10
        try code.appendSlice(a, &.{ 0x49, 0x83, 0xc2, 0x01 }); // add r10, 1
        try code.appendSlice(a, &.{ 0x4d, 0x39, 0xc2 }); // cmp r10, r8
        const back_off = code.items.len;
        try code.appendSlice(a, &.{ 0x0f, 0x82, 0, 0, 0, 0 }); // jb loop_hdr
        try code.append(a, 0xc3); // ret

        mem.writeInt(
            i32,
            code.items[jb_off + 2 ..][0..4],
            @intCast(@as(i64, @intCast(hot_off)) - @as(i64, @intCast(jb_off + 6))),
            .little,
        );
        mem.writeInt(
            i32,
            code.items[back_off + 2 ..][0..4],
            @intCast(@as(i64, @intCast(loop_off)) - @as(i64, @intCast(back_off + 6))),
            .little,
        );

        var refs = [_]image.Relocation{
            .{ .data = .{ .word_idx = @intCast(lea_off + 3), .rodata_offset = 16, .rd = 7 } },
            .{ .call = .{ .word_idx = @intCast(call_off + 1), .callee = 99 } },
        };
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .refs = &refs });

        const ret_off = mem.find(u8, code.items, "\xc3").?;
        const ud2_off = mem.find(u8, code.items, "\x0f\x0b").?;
        const cmp_off = mem.find(u8, code.items, "\x4d\x39\xca").?;
        // Loop header is 16-byte aligned; cold trap and its relocations moved past `ret`.
        try testing.expectEqual(@as(usize, 0), cmp_off % 16);
        try testing.expect(ud2_off > ret_off);
        try testing.expect(refs[0].data.word_idx > ret_off);
        try testing.expect(refs[1].call.word_idx > refs[0].data.word_idx);
        // Hot path before `ret` has zero `ud2`, zero `call`, zero `jmp`, and an inverted `jae` (`73`).
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items[0..ret_off], "\x0f\x0b"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items[0..ret_off], "\xe8"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items[0..ret_off], "\xeb"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items[0..ret_off], "\xe9"));
        try testing.expect(mem.find(u8, code.items[cmp_off..ret_off], "\x73") != null);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run_sysv = try loaded.getFn(
                *const fn (u64, u64, u64, u64, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
                0,
            );
            try testing.expectEqual(@as(u64, 45), run_sysv(0, 0, 0, 0, 10, 10));
            const run_w64 = try loaded.getFn(
                *const fn (u64, u64, u64, u64) callconv(.{ .x86_64_win = .{} }) u64,
                0,
            );
            try testing.expectEqual(@as(u64, 45), run_w64(0, 0, 10, 10));
        }
    }

    // 2. Pattern 2 (`jmp done` before inline `ud2` cold trap) + relocation re-sorting for `clobberMask`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0 }); // call fn1 (at 0, ref at 1)
        try code.appendSlice(a, &.{ 0x48, 0x39, 0xf7 }); // cmp rdi, rsi
        try code.appendSlice(a, &.{ 0x73, 0x08 }); // jae cold (+8: skips add(3) + jmp(5))
        try code.appendSlice(a, &.{ 0x48, 0x01, 0xf8 }); // add rax, rdi
        try code.appendSlice(a, &.{ 0xe9, 0x07, 0x00, 0x00, 0x00 }); // jmp done (+7: skips call(5) + ud2(2))
        const panic_call_off = code.items.len;
        try code.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0 }); // cold: call panic
        try code.appendSlice(a, &.{ 0x0f, 0x0b }); // ud2
        const fn2_call_off = code.items.len;
        try code.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0 }); // done: call fn2
        try code.append(a, 0xc3); // ret

        var refs = [_]image.Relocation{
            .{ .call = .{ .word_idx = 1, .callee = 1 } },
            .{ .call = .{ .word_idx = @intCast(panic_call_off + 1), .callee = 99 } },
            .{ .call = .{ .word_idx = @intCast(fn2_call_off + 1), .callee = 2 } },
        };
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .refs = &refs });

        const ret_off = mem.find(u8, code.items, "\xc3").?;
        const ud2_off = mem.find(u8, code.items, "\x0f\x0b").?;
        // Outlined `cold` moved after `ret`, and `jmp done` was eliminated as a fallthrough jump.
        try testing.expect(ud2_off > ret_off);
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\xe9"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\xeb"));
        // Relocations re-sorted in ascending code order: fn1 (1) < fn2 (2) < panic (99).
        try testing.expectEqual(@as(u32, 1), refs[0].call.callee);
        try testing.expectEqual(@as(u32, 2), refs[1].call.callee);
        try testing.expectEqual(@as(u32, 99), refs[2].call.callee);
        try testing.expect(refs[0].call.word_idx < refs[1].call.word_idx);
        try testing.expect(refs[1].call.word_idx < refs[2].call.word_idx);
        // `clobberMask` walks sorted refs without saturating on unmatched calls.
        try testing.expectEqual(@as(u32, 1), decode.clobberMask(code.items, &refs, 0xffff));
    }

    // 3. Landing calls in hot code and outlined cold block remain sorted by `returns` and verified.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0 }); // call fn1 (0..5)
        try code.appendSlice(a, &.{ 0x48, 0x85, 0xff }); // test rdi, rdi (5..8)
        try code.appendSlice(a, &.{ 0x75, 0x07 }); // jnz ok (8..10 -> 17)
        try code.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0 }); // call panic (10..15)
        try code.appendSlice(a, &.{ 0x0f, 0x0b }); // ud2 (15..17)
        try code.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0 }); // ok: call fn2 (17..22)
        try code.append(a, 0xc3); // ret (22)
        const pad_off: u32 = @intCast(code.items.len); // 23
        try code.append(a, 0xc3); // pad: ret

        var refs = [_]image.Relocation{
            .{ .call = .{ .word_idx = 1, .callee = 1 } },
            .{ .call = .{ .word_idx = 11, .callee = 99 } },
            .{ .call = .{ .word_idx = 18, .callee = 2 } },
        };
        var landings = [_]common.Landing{
            .{ .returns = 5, .pad = pad_off, .catches = false },
            .{ .returns = 15, .pad = pad_off, .catches = true },
            .{ .returns = 22, .pad = pad_off, .catches = false },
        };
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .refs = &refs, .landings = &landings });
        try testing.expect(landings[0].returns < landings[1].returns);
        try testing.expect(landings[1].returns < landings[2].returns);
        try testing.expect(landings[2].catches);
        try testing.expect(mem.find(u8, code.items, "\x0f\x0b").? > landings[0].pad);
    }

    // 4. Negative guards: (a) landing pad in the middle of a cold block must NOT split/outline across it;
    //    (b) non-trapping block ending in `ret` must NOT be outlined; (c) entry trap block must NOT move.
    {
        // (a) Landing pad at `call panic` in the middle of `mov rdi, 1; pad_mid: call panic; ud2`.
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0 }); // call fn1 (0..5)
        try code.appendSlice(a, &.{ 0x48, 0x85, 0xff }); // test rdi, rdi (5..8)
        try code.appendSlice(a, &.{ 0x75, 0x0c }); // jnz ok (8..10 -> 22)
        try code.appendSlice(a, &.{ 0xbf, 0x01, 0x00, 0x00, 0x00 }); // mov edi, 1 (10..15)
        const pad_mid: u32 = @intCast(code.items.len); // 15
        try code.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0 }); // pad_mid: call panic (15..20)
        try code.appendSlice(a, &.{ 0x0f, 0x0b }); // ud2 (20..22)
        try code.append(a, 0xc3); // ok: ret (22)
        var refs = [_]image.Relocation{
            .{ .call = .{ .word_idx = 1, .callee = 1 } },
            .{ .call = .{ .word_idx = pad_mid + 1, .callee = 99 } },
        };
        var landings = [_]common.Landing{
            .{ .returns = 5, .pad = pad_mid, .catches = false },
        };
        const before = try a.dupe(u8, code.items);
        defer a.free(before);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .refs = &refs, .landings = &landings });
        try testing.expectEqualSlices(u8, before, code.items);
        try testing.expectEqual(pad_mid, landings[0].pad);

        // (b) Non-trapping block ending in `ret` stays in place.
        const non_trap = [_]u8{
            0x48, 0x85, 0xff, // test rdi, rdi
            0x75, 0x06, // jnz ok
            0xb8, 0x2a, 0x00, 0x00, 0x00, // mov eax, 42
            0xc3, // ret
            0xb8, 0x01, 0x00, 0x00, 0x00, // ok: mov eax, 1
            0xc3, // ret
        };
        var nt_buf: ArrayListUnmanaged(u8) = .empty;
        defer nt_buf.deinit(a);
        try nt_buf.appendSlice(a, &non_trap);
        try optimize(arena.allocator(), a, &nt_buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, &non_trap, nt_buf.items);

        // (c) Entry block ending in `ud2` stays untouched.
        const entry_trap = [_]u8{ 0xe8, 0, 0, 0, 0, 0x0f, 0x0b };
        var et_buf: ArrayListUnmanaged(u8) = .empty;
        defer et_buf.deinit(a);
        try et_buf.appendSlice(a, &entry_trap);
        var et_refs = [_]image.Relocation{.{ .call = .{ .word_idx = 1, .callee = 1 } }};
        try optimize(arena.allocator(), a, &et_buf, .{}, .strict, .{ .refs = &et_refs });
        try testing.expectEqualSlices(u8, &entry_trap, et_buf.items);
    }
}

test "x86 peephole preserves resumable int3 breakpoints, unsupported encodings, partial writes, and edge layouts" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Resumable `int3` breakpoints: never outlined (alone or before `ud2`), never kills following `jmp`,
    //    never drops prior flags, and resets straight-line known-zero tracking.
    const int3_cases = [_][]const u8{
        // Resumable breakpoint before `mov eax, 42; ret` must NOT be outlined past `ret`.
        &.{ 0x48, 0x85, 0xc0, 0x75, 0x01, 0xcc, 0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3 },
        // Embedded breakpoint before `ud2` (`jnz hot; int3; ud2; hot: ret`) must NOT be outlined.
        &.{ 0x75, 0x03, 0xcc, 0x0f, 0x0b, 0xc3 },
        // Prefixed breakpoint (`66 cc`) before `ud2` must bail out and stay untouched.
        &.{ 0x75, 0x04, 0x66, 0xcc, 0x0f, 0x0b, 0xc3 },
        // Prefixed near branch (`40 0f 85 ...`) must bail out rather than misreading `cc`.
        &.{ 0x40, 0x0f, 0x85, 0x02, 0x00, 0x00, 0x00, 0x0f, 0x0b, 0xc3 },
        // MMX `cvttps2pi mm0, xmm1` (`0f 2c c1`) must bail out rather than killing `mov rax, rdi`.
        &.{ 0x48, 0x89, 0xf8, 0x0f, 0x2c, 0xc1, 0xc3 },
        // Unrelocated direct `call rel32` after removable `mov rax, rax` must bail out without shifting displacement.
        &.{ 0x48, 0x89, 0xc0, 0xe8, 0x00, 0x00, 0x00, 0x00, 0xc3 },
        // Unrelocated RIP-relative `lea rax, [rip+0]` after removable `mov rax, rax` must bail out cleanly.
        &.{ 0x48, 0x89, 0xc0, 0x48, 0x8d, 0x05, 0x00, 0x00, 0x00, 0x00, 0xc3 },
        // `jmp` immediately after `int3` is reachable on resume and must NOT be deleted.
        &.{ 0xcc, 0xeb, 0x03, 0x48, 0x89, 0xf8, 0xc3 },
        // Flags produced by the second `xor eax, eax` before `int3; sete al` are live on resume.
        &.{ 0x31, 0xc0, 0x48, 0x85, 0xff, 0x31, 0xc0, 0xcc, 0x0f, 0x94, 0xc0, 0xc3 },
        // Straight-line zero tracking resets at `int3`, preserving the second `xor eax, eax`.
        &.{ 0x31, 0xc0, 0xcc, 0x31, 0xc0, 0xc3 },
    };
    for (int3_cases) |seq| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, seq);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, seq, buf.items);
    }

    // 2. Decoder bailouts and partial-width / non-full-flag-clobber negative guards.
    const preserve_all = [_][]const u8{
        // High-byte load `mov dh, [rax]` (`8a 30`) without REX must bail out and leave `xor edx, edx` intact.
        &.{ 0x31, 0xd2, 0x8a, 0x30, 0x31, 0xd2, 0x48, 0x89, 0xd0, 0xc3 },
        // High-byte store `mov [rax], ch` (`88 28`) without REX must bail out and leave `mov rcx, rdx` intact.
        &.{ 0x48, 0x89, 0xd1, 0x88, 0x28, 0xc3 },
        // High-byte cmp `cmp [rax], ch` (`38 28`) without REX must bail out and leave `mov rcx, rdx` intact.
        &.{ 0x48, 0x89, 0xd1, 0x38, 0x28, 0xc3 },
        // High-byte xchg `xchg [rax], dh` (`86 30`) without REX must bail out and leave `xor edx, edx` intact.
        &.{ 0x31, 0xd2, 0x86, 0x30, 0x31, 0xd2, 0xc3 },
        // High-byte atomic `lock xadd [rax], ch` (`f0 0f c0 28`) without REX must bail out.
        &.{ 0x31, 0xc9, 0xf0, 0x0f, 0xc0, 0x28, 0x31, 0xc9, 0xc3 },
        // High-byte atomic `lock cmpxchg [rax], dh` (`f0 0f b0 30`) without REX must bail out.
        &.{ 0x48, 0x89, 0xf2, 0xf0, 0x0f, 0xb0, 0x30, 0x48, 0x89, 0xfa, 0xc3 },
        // 16-bit `mov cx, 0` (`66 b9 00 00`) must bail out rather than swallowing `add eax, edx`.
        &.{ 0x31, 0xc0, 0x66, 0xb9, 0x00, 0x00, 0x01, 0xd0, 0x31, 0xc0, 0xc3 },
        // 16-bit `mov r8w, 0` (`66 41 b8 00 00`) must bail out rather than swallowing `add eax, edx`.
        &.{ 0x31, 0xc0, 0x66, 0x41, 0xb8, 0x00, 0x00, 0x01, 0xd0, 0x31, 0xc0, 0xc3 },
        // `REX.B 90` (`49 90` = `xchg rax, r8`) must bail out rather than acting as `nop`.
        &.{ 0x31, 0xc0, 0x49, 0x90, 0x31, 0xc0, 0xc3 },
        // Partial 16-bit `xor ax, ax` (`66 31 c0`) does NOT kill `rax`, so prior `mov rax, rdi` stays live.
        &.{ 0x48, 0x89, 0xf8, 0x66, 0x31, 0xc0, 0xc3 },
        // `setcc` (`0f 94 c0` = `sete al`) is a partial 8-bit write; prior `mov rax, rdi` stays live.
        &.{ 0x48, 0x89, 0xf8, 0x0f, 0x94, 0xc0, 0xc3 },
        // `mul rbx` (`48 f7 e3`) leaves ZF undefined and reads rax; second `xor` before `cmove` stays live.
        &.{ 0x31, 0xc0, 0x48, 0x85, 0xff, 0x75, 0x09, 0x31, 0xc0, 0x48, 0xf7, 0xe3, 0x48, 0x0f, 0x44, 0xc6, 0xc3 },
        // `div rbx` (`48 f7 f3`) reads rax and rdx; `mov rdx, rdi` stays live.
        &.{ 0x48, 0x89, 0xfa, 0x48, 0xf7, 0xf3, 0xc3 },
    };
    for (preserve_all) |seq| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, seq);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, seq, buf.items);
    }

    // 3. Landing pad on a redirected dead move updates to the next instruction cleanly.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0 }); // call fn1 (0..5)
        try code.appendSlice(a, &.{ 0xeb, 0x06 }); // jmp done (5..7 -> 13)
        // pad (at 7): dead `mov rcx, rdi` overwritten immediately by `mov rcx, rsi`
        try code.appendSlice(a, &.{ 0x48, 0x89, 0xf9 }); // pad: mov rcx, rdi (7..10, deleted!)
        try code.appendSlice(a, &.{ 0x48, 0x89, 0xf1 }); // mov rcx, rsi (10..13)
        try code.appendSlice(a, &.{ 0x48, 0x01, 0xc8 }); // done: add rax, rcx (13..16)
        try code.append(a, 0xc3); // ret (16)
        var refs = [_]image.Relocation{.{ .call = .{ .word_idx = 1, .callee = 1 } }};
        var landings = [_]common.Landing{.{ .returns = 5, .pad = 7, .catches = false }};
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .refs = &refs, .landings = &landings });
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x89\xf9"));
        try testing.expectEqualSlices(u8, &.{ 0x48, 0x89, 0xf1 }, code.items[landings[0].pad..][0..3]);
    }

    // 4. Adjacent terminal trap blocks both outline cleanly across passes, and interior branch target prevents split.
    {
        var adj: ArrayListUnmanaged(u8) = .empty;
        defer adj.deinit(a);
        try adj.appendSlice(a, &.{ 0x48, 0x85, 0xff }); // test rdi, rdi
        try adj.appendSlice(a, &.{ 0x74, 0x0c }); // jz cold2 (+12: skips test(3)+jnz(2)+call1(5)+ud2(2))
        try adj.appendSlice(a, &.{ 0x48, 0x85, 0xf6 }); // test rsi, rsi
        try adj.appendSlice(a, &.{ 0x75, 0x0e }); // jnz hot (+14: skips cold1(7)+cold2(7))
        try adj.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0, 0x0f, 0x0b }); // cold1: call p1; ud2
        try adj.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0, 0x0f, 0x0b }); // cold2: call p2; ud2
        try adj.append(a, 0xc3); // hot: ret
        var adj_refs = [_]image.Relocation{
            .{ .call = .{ .word_idx = 11, .callee = 1 } },
            .{ .call = .{ .word_idx = 18, .callee = 2 } },
        };
        try optimize(arena.allocator(), a, &adj, .{}, .strict, .{ .refs = &adj_refs });
        const ret_off = mem.find(u8, adj.items, "\xc3").?;
        try testing.expectEqual(@as(usize, 0), mem.count(u8, adj.items[0..ret_off], "\x0f\x0b"));
        try testing.expectEqual(@as(usize, 2), mem.count(u8, adj.items[ret_off..], "\x0f\x0b"));

        // Interior branch target into cold block prevents splitting across it.
        var interior: ArrayListUnmanaged(u8) = .empty;
        defer interior.deinit(a);
        try interior.appendSlice(a, &.{ 0x48, 0x85, 0xff }); // test rdi, rdi
        try interior.appendSlice(a, &.{ 0x74, 0x0a }); // jz mid (+10: skips test(3)+jnz(2)+mov edi,1(5))
        try interior.appendSlice(a, &.{ 0x48, 0x85, 0xf6 }); // test rsi, rsi
        try interior.appendSlice(a, &.{ 0x75, 0x0c }); // jnz ok (+12: skips mov(5)+call(5)+ud2(2))
        try interior.appendSlice(a, &.{ 0xbf, 0x01, 0x00, 0x00, 0x00 }); // mov edi, 1
        try interior.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0, 0x0f, 0x0b }); // mid: call panic; ud2
        try interior.append(a, 0xc3); // ok: ret
        var int_refs = [_]image.Relocation{.{ .call = .{ .word_idx = 16, .callee = 99 } }};
        const before = try a.dupe(u8, interior.items);
        defer a.free(before);
        try optimize(arena.allocator(), a, &interior, .{}, .strict, .{ .refs = &int_refs });
        try testing.expectEqualSlices(u8, before, interior.items);
    }

    // 5. Outlined 26-byte thread-local site mixed with hot relocations preserves exact TLS bytes and sorted refs.
    {
        var tls_bytes: [image.thread_site]u8 = undefined;
        for (&tls_bytes, 0..) |*b, idx| b.* = @intCast(0xa0 + idx);
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0 }); // hot call fn1 (0..5, ref at 1)
        try code.appendSlice(a, &.{ 0x48, 0x85, 0xff }); // test rdi, rdi (5..8)
        try code.appendSlice(a, &.{ 0x75, @intCast(image.thread_site + 2) }); // jnz hot2 (8..10)
        const tls_off: u32 = @intCast(code.items.len); // 10
        try code.appendSlice(a, &tls_bytes); // 26-byte TLS site
        try code.appendSlice(a, &.{ 0x0f, 0x0b }); // ud2
        const fn2_off: u32 = @intCast(code.items.len);
        try code.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0 }); // hot2: call fn2
        try code.append(a, 0xc3); // ret
        var refs = [_]image.Relocation{
            .{ .call = .{ .word_idx = 1, .callee = 1 } },
            .{ .global = .{ .word_idx = tls_off, .target = .{ .thread = 7 }, .rd = 0 } },
            .{ .call = .{ .word_idx = fn2_off + 1, .callee = 2 } },
        };
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .refs = &refs });
        const ret_off = mem.find(u8, code.items, "\xc3").?;
        try testing.expect(refs[2] == .global and refs[2].global.target == .thread);
        try testing.expect(refs[2].global.word_idx > ret_off);
        try testing.expectEqualSlices(u8, &tls_bytes, code.items[refs[2].global.word_idx..][0..image.thread_site]);
        try testing.expect(refs[0].call.word_idx < refs[1].call.word_idx);
        try testing.expect(refs[1].call.word_idx < refs[2].global.word_idx);
    }

    // 6. Outlining that forces a short `jcc rel8` to widen to `jcc rel32` while preserving 16-byte loop alignment.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &.{ 0x31, 0xc0 }); // xor eax, eax
        const loop_off = code.items.len;
        try code.appendSlice(a, &.{ 0x48, 0x39, 0xf7 }); // cmp rdi, rsi
        try code.appendSlice(a, &.{ 0x72, 0x02 }); // short jb hot (+2: skips ud2)
        try code.appendSlice(a, &.{ 0x0f, 0x0b }); // inline ud2 (outlined >127 bytes away!)
        // 36 * 4 = 144 bytes of hot loop body forces inverted `jae cold_tail` to widen to 6-byte `0f 83 rel32`.
        for (0..36) |_| try code.appendSlice(a, &.{ 0x48, 0x83, 0xc0, 0x01 });
        try code.appendSlice(a, &.{ 0x48, 0x83, 0xc7, 0x01 }); // add rdi, 1
        try code.appendSlice(a, &.{ 0x48, 0x39, 0xd7 }); // cmp rdi, rdx
        const back_off = code.items.len;
        try code.appendSlice(a, &.{ 0x0f, 0x82, 0, 0, 0, 0 }); // jb loop_hdr
        try code.append(a, 0xc3); // ret
        mem.writeInt(
            i32,
            code.items[back_off + 2 ..][0..4],
            @intCast(@as(i64, @intCast(loop_off)) - @as(i64, @intCast(back_off + 6))),
            .little,
        );

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        const cmp_off = mem.find(u8, code.items, "\x48\x39\xf7").?;
        const ret_off = mem.find(u8, code.items, "\xc3").?;
        const ud2_off = mem.find(u8, code.items, "\x0f\x0b").?;
        try testing.expectEqual(@as(usize, 0), cmp_off % 16);
        try testing.expect(ud2_off > ret_off);
        // Widened 6-byte `jae rel32` (`0f 83`) right after `cmp rdi, rsi`.
        try testing.expectEqualSlices(u8, &.{ 0x0f, 0x83 }, code.items[cmp_off + 3 ..][0..2]);
    }
}

test "x86 peephole eliminates redundant test/cmp-0 after 64-bit ALU ops while guarding OF/CF and targets" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive cases: `sub`/`add`/`and`/`or`/`xor` + `test r64, r64` (or `cmp r64, 0`) -> `test` deleted.
    const elim_cases = [_]struct { input: []const u8, expected: []const u8 }{
        // sub rdi, 1; test rdi, rdi; jne +0 (to ret); ret -> test deleted
        .{
            .input = &.{ 0x48, 0x83, 0xef, 0x01, 0x48, 0x85, 0xff, 0x75, 0x03, 0x48, 0x89, 0xf8, 0xc3 },
            .expected = &.{ 0x48, 0x83, 0xef, 0x01, 0x75, 0x03, 0x48, 0x89, 0xf8, 0xc3 },
        },
        // sub rdi, 1; cmp rdi, 0 (imm8); je +3; mov rax, rdi; ret -> cmp folded then deleted
        .{
            .input = &.{ 0x48, 0x83, 0xef, 0x01, 0x48, 0x83, 0xff, 0x00, 0x74, 0x03, 0x48, 0x89, 0xf8, 0xc3 },
            .expected = &.{ 0x48, 0x83, 0xef, 0x01, 0x74, 0x03, 0x48, 0x89, 0xf8, 0xc3 },
        },
        // add rax, rdi; cmp rax, 0 (imm32); js +3; mov rax, rsi; ret -> cmp folded then deleted
        .{
            .input = &.{
                0x48, 0x01, 0xf8,
                0x48, 0x81, 0xf8,
                0x00, 0x00, 0x00,
                0x00, 0x78, 0x03,
                0x48, 0x89, 0xf0,
                0xc3,
            },
            .expected = &.{ 0x48, 0x01, 0xf8, 0x78, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        },
        // add rax, rdi; mov [rsp+8], rdx; test rax, rax; cmove rax, rcx; ret (intervening non-flag store)
        .{
            .input = &.{
                0x48, 0x01, 0xf8,
                0x48, 0x89, 0x54,
                0x24, 0x08, 0x48,
                0x85, 0xc0, 0x48,
                0x0f, 0x44, 0xc1,
                0xc3,
            },
            .expected = &.{
                0x48, 0x01, 0xf8,
                0x48, 0x89, 0x54,
                0x24, 0x08, 0x48,
                0x0f, 0x44, 0xc1,
                0xc3,
            },
        },
        // sub rax, rdi; test rax, rax; sete al; ret
        .{
            .input = &.{ 0x48, 0x29, 0xf8, 0x48, 0x85, 0xc0, 0x0f, 0x94, 0xc0, 0xc3 },
            .expected = &.{ 0x48, 0x29, 0xf8, 0x0f, 0x94, 0xc0, 0xc3 },
        },
        // and rdi, rsi; test rdi, rdi; jg +3; mov rax, rsi; ret (logic clears OF/CF -> all CCs safe!)
        .{
            .input = &.{ 0x48, 0x21, 0xf7, 0x48, 0x85, 0xff, 0x7f, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
            .expected = &.{ 0x48, 0x21, 0xf7, 0x7f, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        },
        // or r8, r9; test r8, r8; jle +3; mov rax, r8; ret (high regs + signed CC)
        .{
            .input = &.{ 0x4d, 0x09, 0xc8, 0x4d, 0x85, 0xc0, 0x7e, 0x03, 0x4c, 0x89, 0xc0, 0xc3 },
            .expected = &.{ 0x4d, 0x09, 0xc8, 0x7e, 0x03, 0x4c, 0x89, 0xc0, 0xc3 },
        },
        // xor rax, [rdi]; test rax, rax; setg al; ret (reg-mem logic op + setg)
        .{
            .input = &.{ 0x48, 0x33, 0x07, 0x48, 0x85, 0xc0, 0x0f, 0x9f, 0xc0, 0xc3 },
            .expected = &.{ 0x48, 0x33, 0x07, 0x0f, 0x9f, 0xc0, 0xc3 },
        },
        // Duplicate `test rdi, rdi; test rdi, rdi; jl +3; mov rax, rsi; ret` -> 2nd test deleted.
        .{
            .input = &.{ 0x48, 0x85, 0xff, 0x48, 0x85, 0xff, 0x7c, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
            .expected = &.{ 0x48, 0x85, 0xff, 0x7c, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        },
        // Interaction: `sub rdi, 1; mov eax, 0; test rdi, rdi; je +3; mov rax, rdi; ret`
        // deletes `test rdi, rdi` and preserves `mov eax, 0` (must NOT turn into `xor eax, eax`!).
        .{
            .input = &.{
                0x48, 0x83, 0xef, 0x01,
                0xb8, 0x00, 0x00, 0x00,
                0x00, 0x48, 0x85, 0xff,
                0x74, 0x03, 0x48, 0x89,
                0xf8, 0xc3,
            },
            .expected = &.{
                0x48, 0x83, 0xef, 0x01,
                0xb8, 0x00, 0x00, 0x00,
                0x00, 0x74, 0x03, 0x48,
                0x89, 0xf8, 0xc3,
            },
        },
        // Non-zero immediate `shl rdi, 1` sets ZF/SF/PF identically to `test rdi, rdi`.
        .{
            .input = &.{ 0x48, 0xc1, 0xe7, 0x01, 0x48, 0x85, 0xff, 0x74, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
            .expected = &.{ 0x48, 0xc1, 0xe7, 0x01, 0x74, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        },
    };
    for (elim_cases) |case| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, case.input);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, case.expected, buf.items);
    }

    // 2. Negative guards: OF/CF-sensitive CCs after `sub`/`add` MUST keep `test r, r`, as must
    //    target-live OF/CF, `add rsp`, modified `r`, `lea`/`imul`/`shl`, 32-bit ALU, `shl cl`,
    //    incoming target at `test`, and `int3`.
    const preserve = [_][]const u8{
        // sub + test + jo / jno / jl / jge / jle / jg / jb / jae / jbe / ja (all 10 OF/CF CCs)
        &.{ 0x48, 0x29, 0xf7, 0x48, 0x85, 0xff, 0x70, 0x03, 0x48, 0x89, 0xf0, 0xc3 }, // jo
        &.{ 0x48, 0x29, 0xf7, 0x48, 0x85, 0xff, 0x71, 0x03, 0x48, 0x89, 0xf0, 0xc3 }, // jno
        &.{ 0x48, 0x29, 0xf7, 0x48, 0x85, 0xff, 0x7c, 0x03, 0x48, 0x89, 0xf0, 0xc3 }, // jl
        &.{ 0x48, 0x29, 0xf7, 0x48, 0x85, 0xff, 0x7d, 0x03, 0x48, 0x89, 0xf0, 0xc3 }, // jge
        &.{ 0x48, 0x29, 0xf7, 0x48, 0x85, 0xff, 0x7e, 0x03, 0x48, 0x89, 0xf0, 0xc3 }, // jle
        &.{ 0x48, 0x29, 0xf7, 0x48, 0x85, 0xff, 0x7f, 0x03, 0x48, 0x89, 0xf0, 0xc3 }, // jg
        &.{ 0x48, 0x29, 0xf7, 0x48, 0x85, 0xff, 0x72, 0x03, 0x48, 0x89, 0xf0, 0xc3 }, // jb
        &.{ 0x48, 0x29, 0xf7, 0x48, 0x85, 0xff, 0x73, 0x03, 0x48, 0x89, 0xf0, 0xc3 }, // jae
        &.{ 0x48, 0x29, 0xf7, 0x48, 0x85, 0xff, 0x76, 0x03, 0x48, 0x89, 0xf0, 0xc3 }, // jbe
        &.{ 0x48, 0x29, 0xf7, 0x48, 0x85, 0xff, 0x77, 0x03, 0x48, 0x89, 0xf0, 0xc3 }, // ja
        // add + test + setl / cmovg
        &.{ 0x48, 0x01, 0xf0, 0x48, 0x85, 0xc0, 0x0f, 0x9c, 0xc0, 0xc3 },
        &.{ 0x48, 0x01, 0xf0, 0x48, 0x85, 0xc0, 0x48, 0x0f, 0x4f, 0xc2, 0xc3 },
        // `je target` reads ZF, but `target` reads OF via `setl al`!
        &.{
            0x48, 0x29, 0xf7, // sub rdi, rsi
            0x48, 0x85, 0xff, // test rdi, rdi
            0x74, 0x01, // je target (+1: skips ret)
            0xc3, // ret
            0x0f, 0x9c, 0xc0, // target: setl al
            0xc3, // ret
        },
        // `add rsp, 16` clobbers flags between `sub` and `test`.
        &.{ 0x48, 0x83, 0xef, 0x01, 0x48, 0x83, 0xc4, 0x10, 0x48, 0x85, 0xff, 0x74, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        // `lea rdi, [rdi+8]` overwrites `rdi` between `sub` and `test`.
        &.{ 0x48, 0x83, 0xef, 0x01, 0x48, 0x8d, 0x7f, 0x08, 0x48, 0x85, 0xff, 0x74, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        // Non-flag-setting `lea`, non-matching `imul`, variable/zero-count shifts, and rotates must not drop `test`.
        &.{ 0x48, 0x8d, 0x7e, 0x01, 0x48, 0x85, 0xff, 0x74, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        &.{ 0x48, 0x0f, 0xaf, 0xfe, 0x48, 0x85, 0xff, 0x74, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        &.{ 0x48, 0xd3, 0xe7, 0x48, 0x85, 0xff, 0x74, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        &.{ 0x48, 0xc1, 0xe7, 0x40, 0x48, 0x85, 0xff, 0x74, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        &.{ 0x48, 0xc1, 0xcf, 0x01, 0x48, 0x85, 0xff, 0x74, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        &.{ 0x48, 0xc1, 0xe7, 0x01, 0x48, 0x85, 0xff, 0x7c, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        // 32-bit `add edi, esi` sets SF from bit 31, not bit 63 of `rdi`.
        &.{ 0x01, 0xf7, 0x48, 0x85, 0xff, 0x78, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        // Intervening `flags_clobber` ops (immediate shift `c1`, variable shift `d3`, `imul`) invalidate prior ALU
        // flags.
        &.{ 0x48, 0x01, 0xf7, 0xc1, 0xe2, 0x01, 0x48, 0x85, 0xff, 0x74, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        &.{ 0x48, 0x01, 0xf7, 0x48, 0xd3, 0xe2, 0x48, 0x85, 0xff, 0x74, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        &.{ 0x48, 0x01, 0xf7, 0x49, 0x0f, 0xaf, 0xd0, 0x48, 0x85, 0xff, 0x74, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        // Variable shift `shl rdx, cl` leaves OF/CF untouched when cl == 0 before `jl`.
        &.{ 0x48, 0x29, 0xf7, 0x48, 0x85, 0xff, 0x48, 0xd3, 0xe2, 0x7c, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
        // Incoming jump target at `test rdi, rdi`.
        &.{
            0x48, 0x83, 0xef, 0x01, // sub rdi, 1
            0x74, 0x03, // je lbl
            0x48, 0x89, 0xf7, // mov rdi, rsi
            0x48, 0x85, 0xff, // lbl: test rdi, rdi
            0x74, 0x03, // je done
            0x48, 0x89, 0xf8, // mov rax, rdi
            0xc3, // done: ret
        },
        // Resumable `int3` breakpoint after `test`.
        &.{ 0x48, 0x83, 0xef, 0x01, 0x48, 0x85, 0xff, 0xcc, 0x74, 0x03, 0x48, 0x89, 0xf0, 0xc3 },
    };
    for (preserve) |seq| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, seq);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, seq, buf.items);
    }

    // Step-budget exhaustion (> `flag_scan_steps_max` flag-preserving instructions before `ret`) keeps `test`.
    {
        var long_seq: ArrayListUnmanaged(u8) = .empty;
        defer long_seq.deinit(a);
        try long_seq.appendSlice(a, &.{ 0x48, 0x83, 0xef, 0x01 }); // sub rdi, 1
        try long_seq.appendSlice(a, &.{ 0x48, 0x85, 0xff }); // test rdi, rdi (must stay!)
        for (0..flag_scan_steps_max) |_| {
            try long_seq.appendSlice(a, &.{ 0x48, 0x8d, 0x40, 0x01 }); // lea rax, [rax+1] (no flags)
        }
        try long_seq.append(a, 0xc3);
        const before = try a.dupe(u8, long_seq.items);
        defer a.free(before);
        try optimize(arena.allocator(), a, &long_seq, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, before, long_seq.items);
    }

    // 3. SysV + Win64 JIT execution proof:
    //    (a) `sub` + `mov eax, 0` + deleted `test` + `je` returns 0 when arg==1 else arg-1.
    //    (b) `sub` + preserved `test` + `jl` returns 1 iff (i64)(a -% b) < 0 even on signed overflow (INT64_MIN - 1).
    if (comptime @import("builtin").cpu.arch == .x86_64) {
        {
            var code: ArrayListUnmanaged(u8) = .empty;
            defer code.deinit(a);
            try code.appendSlice(a, elim_cases[9].input);
            try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 0), run(1));
            try testing.expectEqual(@as(u64, 41), run(42));
            try testing.expectEqual(@as(u64, math.maxInt(u64)), run(0));
        }
        {
            // Win64: sub rcx, rdx; test rcx, rcx; mov eax, 0; setl al; ret
            // On INT64_MIN - 1 -> wraps to INT64_MAX (>= 0), so `test + setl` MUST return 0 (not 1!).
            var code: ArrayListUnmanaged(u8) = .empty;
            defer code.deinit(a);
            try code.appendSlice(a, &.{
                0x48, 0x29, 0xd1, // sub rcx, rdx
                0x48, 0x85, 0xc9, // test rcx, rcx (MUST be preserved!)
                0xb8, 0x00, 0x00, 0x00, 0x00, // mov eax, 0 (MUST stay mov $0!)
                0x0f, 0x9c, 0xc0, // setl al
                0xc3,
            });
            try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
            try testing.expect(mem.find(u8, code.items, "\x48\x85\xc9") != null);
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run_w64 = try loaded.getFn(*const fn (i64, i64) callconv(.{ .x86_64_win = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 0), run_w64(math.minInt(i64), 1));
            try testing.expectEqual(@as(u64, 1), run_w64(0, 1));
            try testing.expectEqual(@as(u64, 0), run_w64(5, 5));
        }
    }
}

test "x86 peephole performs multi-slot RSP store-load forwarding with strict aliasing and overwrite guards" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Multi-slot forwarding across non-overlapping `[rsp+d]` stores, intervening ALU, and self-reload deletion.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &.{ 0x48, 0x83, 0xec, 0x28 }); // sub rsp, 40
        try code.appendSlice(a, &.{ 0x48, 0x89, 0x7c, 0x24, 0x08 }); // mov [rsp+8], rdi
        try code.appendSlice(a, &.{ 0x48, 0x89, 0x74, 0x24, 0x10 }); // mov [rsp+16], rsi
        try code.appendSlice(a, &.{ 0x48, 0x83, 0xc2, 0x05 }); // add rdx, 5
        try code.appendSlice(a, &.{ 0x48, 0x8b, 0x7c, 0x24, 0x08 }); // mov rdi, [rsp+8] -> deleted!
        try code.appendSlice(a, &.{ 0x4c, 0x8b, 0x44, 0x24, 0x08 }); // mov r8, [rsp+8] -> mov r8, rdi
        try code.appendSlice(a, &.{ 0x48, 0x8b, 0x44, 0x24, 0x10 }); // mov rax, [rsp+16] -> mov rax, rsi
        try code.appendSlice(a, &.{ 0x4c, 0x01, 0xc0 }); // add rax, r8
        try code.appendSlice(a, &.{ 0x48, 0x01, 0xd0 }); // add rax, rdx
        try code.appendSlice(a, &.{ 0x48, 0x83, 0xc4, 0x28 }); // add rsp, 40
        try code.append(a, 0xc3); // ret
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x8b"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4c\x8b"));

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 40);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 100 + 200 + 35), run(100, 200, 30));
        }
    }

    // 2. Forwarding into `rax` MUST invalidate any other tracked slot whose `r_src` is `rax`
    //    when an intervening use prevents reordering!
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &.{ 0x48, 0x89, 0x7c, 0x24, 0x08 }); // mov [rsp+8], rdi
        try code.appendSlice(a, &.{ 0x48, 0x89, 0x44, 0x24, 0x10 }); // mov [rsp+16], rax
        // mov rax, [rsp+8] -> mov rax, rdi (kills slot 16!)
        try code.appendSlice(a, &.{ 0x48, 0x8b, 0x44, 0x24, 0x08 });
        try code.appendSlice(a, &.{ 0x48, 0x83, 0xc0, 0x01 }); // add rax, 1
        try code.appendSlice(a, &.{ 0x48, 0x8b, 0x54, 0x24, 0x10 }); // mov rdx, [rsp+16] (MUST stay load!)
        try code.appendSlice(a, &.{ 0x48, 0x01, 0xd0 }); // add rax, rdx
        try code.append(a, 0xc3);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x48\x8b\x54\x24\x10"));
    }

    // 2b. Adjacent anti-dependent stack loads (`mov rdx, [rsp+0]; mov rsi, [rsp+8]` where [rsp+0]=rax, [rsp+8]=rdx)
    //     swap to `mov rsi, rdx; mov rdx, rax` so neither stalls, while swap cycles (`dst2 == src1`) stay safe.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 16);
        try x86.enc.movReg64(&code, a, .rax, .rdi);
        try x86.enc.movReg64(&code, a, .rdx, .rsi);
        try x86.enc.storeRsp64(&code, a, .rax, 0);
        try x86.enc.storeRsp64(&code, a, .rdx, 8);
        try x86.enc.loadRsp64(&code, a, .rdx, 0); // would clobber rdx
        try x86.enc.loadRsp64(&code, a, .rsi, 8); // needs rdx!
        try x86.enc.loadRsp64(&code, a, .rcx, 8); // 3rd load from [rsp+8] must forward from rsi, NOT clobbered rdx!
        try x86.enc.shlImm64(&code, a, .rdx, 8);
        try x86.enc.addReg64(&code, a, .rdx, .rsi);
        try x86.enc.addReg64(&code, a, .rdx, .rcx);
        try x86.enc.movReg64(&code, a, .rax, .rdx);
        try x86.enc.addImm64(&code, a, .rsp, 16);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x8b"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 16);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, (0x12 << 8) + 0x34 + 0x34), run(0x12, 0x34));
        }

        // Negative control: swap cycle (`mov rdx, [rsp+0]; mov rax, [rsp+8]`) must NOT drop the second load.
        var cyc: ArrayListUnmanaged(u8) = .empty;
        defer cyc.deinit(a);
        try x86.enc.storeRsp64(&cyc, a, .rax, 0);
        try x86.enc.storeRsp64(&cyc, a, .rdx, 8);
        try x86.enc.loadRsp64(&cyc, a, .rdx, 0);
        try x86.enc.loadRsp64(&cyc, a, .rax, 8);
        try x86.enc.subReg64(&cyc, a, .rax, .rdx);
        try x86.enc.ret(&cyc, a);
        try optimize(arena.allocator(), a, &cyc, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, cyc.items, "\x48\x8b\x44\x24\x08"));
    }

    // 3. Negative aliasing/invalidation guards: non-RSP store, overlapping `[rsp+d+4]` store,
    //    32-bit partial RSP store, SIB indexed RSP store, `sub rsp`, direct SP writes (`bts rsp, 3`),
    //    `r_src` overwrite, `rd2` overwrite (`mul rbx` clobbers `rdx`), `mfence` and REX-prefixed `mfence`,
    //    negative displacement overlap (`[rsp-8]` vs `[rsp-4]`), and incoming jump target on the load.
    const preserve = [_][]const u8{
        // Non-RSP store `mov [rdi], rax` may alias `[rsp+8]`.
        &.{ 0x48, 0x89, 0x54, 0x24, 0x08, 0x48, 0x89, 0x07, 0x48, 0x8b, 0x44, 0x24, 0x08, 0xc3 },
        // Overlapping 64-bit store `mov [rsp+12], rsi` clobbers upper half of `[rsp+8]`.
        &.{ 0x48, 0x89, 0x7c, 0x24, 0x08, 0x48, 0x89, 0x74, 0x24, 0x0c, 0x48, 0x8b, 0x44, 0x24, 0x08, 0xc3 },
        // Negative-displacement overlapping store `mov [rsp-4], rsi` clobbers upper half of `[rsp-8]`.
        &.{ 0x48, 0x89, 0x7c, 0x24, 0xf8, 0x48, 0x89, 0x74, 0x24, 0xfc, 0x48, 0x8b, 0x44, 0x24, 0xf8, 0xc3 },
        // Partial 32-bit store `mov dword [rsp+8], esi` clobbers low half of `[rsp+8]`.
        &.{ 0x48, 0x89, 0x7c, 0x24, 0x08, 0x89, 0x74, 0x24, 0x08, 0x48, 0x8b, 0x44, 0x24, 0x08, 0xc3 },
        // SIB indexed store `mov [rsp+rcx*8+8], rsi` may alias `[rsp+8]`.
        &.{ 0x48, 0x89, 0x7c, 0x24, 0x08, 0x48, 0x89, 0x74, 0xcc, 0x08, 0x48, 0x8b, 0x44, 0x24, 0x08, 0xc3 },
        // `sub rsp, 8` shifts all `[rsp+d]` addresses.
        &.{ 0x48, 0x89, 0x7c, 0x24, 0x08, 0x48, 0x83, 0xec, 0x08, 0x48, 0x8b, 0x44, 0x24, 0x08, 0xc3 },
        // Direct SP write `bts rsp, 3` (`48 0f ba ec 03`) modifies RSP without `.sp_set`.
        &.{ 0x48, 0x89, 0x7c, 0x24, 0x08, 0x48, 0x0f, 0xba, 0xec, 0x03, 0x48, 0x8b, 0x44, 0x24, 0x08, 0xc3 },
        // `r_src` (`rdi`) overwritten by `add rdi, 1`.
        &.{ 0x48, 0x89, 0x7c, 0x24, 0x08, 0x48, 0x83, 0xc7, 0x01, 0x48, 0x8b, 0x44, 0x24, 0x08, 0xc3 },
        // `rd2` (`rdx`) overwritten by `mul rbx` (`48 f7 e3`).
        &.{ 0x48, 0x89, 0x54, 0x24, 0x08, 0x48, 0xf7, 0xe3, 0x48, 0x8b, 0x4c, 0x24, 0x08, 0xc3 },
        // `mfence` (`0f ae f0`) and REX-prefixed `mfence` (`40 0f ae f0`) prevent forwarding across barriers.
        &.{ 0x48, 0x89, 0x7c, 0x24, 0x08, 0x0f, 0xae, 0xf0, 0x48, 0x8b, 0x44, 0x24, 0x08, 0xc3 },
        &.{ 0x48, 0x89, 0x7c, 0x24, 0x08, 0x40, 0x0f, 0xae, 0xf0, 0x48, 0x8b, 0x44, 0x24, 0x08, 0xc3 },
        // Incoming jump target on `mov rax, [rsp+8]`.
        &.{
            0x48, 0x85, 0xf6, // test rsi, rsi
            0x74, 0x05, // je load
            0x48, 0x89, 0x7c, 0x24, 0x08, // mov [rsp+8], rdi
            0x48, 0x8b, 0x44, 0x24, 0x08, // load: mov rax, [rsp+8]
            0xc3,
        },
    };
    for (preserve) |seq| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, seq);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, seq, buf.items);
    }

    // 4. Relocated `call`, landing-pad entry on load, 8-slot table eviction, and >16-instruction window exhaustion.
    {
        const call_seq = [_]u8{
            0x48, 0x89, 0x7c, 0x24, 0x08, // mov [rsp+8], rdi
            0xe8, 0, 0, 0, 0, // call callee
            0x48, 0x8b, 0x44, 0x24, 0x08, // mov rax, [rsp+8]
            0xc3,
        };
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, &call_seq);
        var refs = [_]image.Relocation{.{ .call = .{ .word_idx = 6, .callee = 1 } }};
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{ .refs = &refs });
        try testing.expectEqualSlices(u8, &call_seq, buf.items);

        // Landing pad targeting `mov rax, [rsp+8]` resets the table (incoming != 0).
        const pad_seq = [_]u8{
            0xe8, 0, 0, 0, 0, // call callee (0..5)
            0x48, 0x89, 0x7c, 0x24, 0x08, // mov [rsp+8], rdi (5..10)
            0x48, 0x8b, 0x44, 0x24, 0x08, // pad: mov rax, [rsp+8] (10..15)
            0xc3,
        };
        var pad_buf: ArrayListUnmanaged(u8) = .empty;
        defer pad_buf.deinit(a);
        try pad_buf.appendSlice(a, &pad_seq);
        var pad_refs = [_]image.Relocation{.{ .call = .{ .word_idx = 1, .callee = 1 } }};
        var landings = [_]common.Landing{.{ .returns = 5, .pad = 10, .catches = false }};
        try optimize(arena.allocator(), a, &pad_buf, .{}, .strict, .{ .refs = &pad_refs, .landings = &landings });
        try testing.expectEqualSlices(u8, &pad_seq, pad_buf.items);

        // `rsp_table_cap + 1` distinct non-overlapping stores evict the oldest slot (`[rsp+8]`) while keeping the last.
        var evict: ArrayListUnmanaged(u8) = .empty;
        defer evict.deinit(a);
        const last_disp: u8 = @intCast((rsp_table_cap + 1) * 8);
        for (0..rsp_table_cap + 1) |k| {
            try evict.appendSlice(a, &.{ 0x48, 0x89, 0x7c, 0x24, @intCast((k + 1) * 8) }); // mov [rsp+8*(k+1)], rdi
        }
        try evict.appendSlice(a, &.{ 0x48, 0x8b, 0x44, 0x24, 0x08 }); // mov rax, [rsp+8] (evicted -> stays load!)
        // mov rdx, [rsp+last] (forwarded -> mov rdx, rdi!)
        try evict.appendSlice(a, &.{ 0x48, 0x8b, 0x54, 0x24, last_disp });
        try evict.append(a, 0xc3);
        try optimize(arena.allocator(), a, &evict, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, evict.items, "\x48\x8b\x44\x24\x08"));
        const last_load = [_]u8{ 0x48, 0x8b, 0x54, 0x24, last_disp };
        try testing.expectEqual(@as(usize, 0), mem.count(u8, evict.items, &last_load));

        // `rsp_window_insts` intervening live instructions put the load past the window, preventing forwarding.
        var far: ArrayListUnmanaged(u8) = .empty;
        defer far.deinit(a);
        try far.appendSlice(a, &.{ 0x48, 0x89, 0x7c, 0x24, 0x08 }); // mov [rsp+8], rdi
        for (0..rsp_window_insts) |_| try far.appendSlice(a, &.{ 0x48, 0x83, 0xc6, 0x01 }); // add rsi, 1
        try far.appendSlice(a, &.{ 0x48, 0x8b, 0x44, 0x24, 0x08 }); // mov rax, [rsp+8] (expired -> stays load!)
        try far.append(a, 0xc3);
        try optimize(arena.allocator(), a, &far, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, far.items, "\x48\x8b\x44\x24\x08"));

        // Overwritten straight-line `[rsp+8]` store whose only read was forwarded is eliminated,
        // while an intervening non-RSP memory load preserves the earlier store.
        var dse: ArrayListUnmanaged(u8) = .empty;
        defer dse.deinit(a);
        try dse.appendSlice(a, &.{ 0x48, 0x89, 0x7c, 0x24, 0x08 }); // mov [rsp+8], rdi (dead!)
        try dse.appendSlice(a, &.{ 0x48, 0x33, 0x74, 0x24, 0x08 }); // xor rsi, [rsp+8] -> xor rsi, rdi
        try dse.appendSlice(a, &.{ 0x48, 0x89, 0x74, 0x24, 0x08 }); // mov [rsp+8], rsi (overwrites!)
        try dse.append(a, 0xc3);
        try optimize(arena.allocator(), a, &dse, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 0), mem.count(u8, dse.items, "\x48\x89\x7c\x24\x08"));
        try testing.expectEqual(@as(usize, 1), mem.count(u8, dse.items, "\x48\x89\x74\x24\x08"));

        var keep_dse: ArrayListUnmanaged(u8) = .empty;
        defer keep_dse.deinit(a);
        try keep_dse.appendSlice(a, &.{ 0x48, 0x89, 0x7c, 0x24, 0x08 }); // mov [rsp+8], rdi
        try keep_dse.appendSlice(a, &.{ 0x48, 0x8b, 0x02 }); // mov rax, [rdx] (may alias [rsp+8]!)
        try keep_dse.appendSlice(a, &.{ 0x48, 0x89, 0x74, 0x24, 0x08 }); // mov [rsp+8], rsi
        try keep_dse.append(a, 0xc3);
        try optimize(arena.allocator(), a, &keep_dse, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, keep_dse.items, "\x48\x89\x7c\x24\x08"));
    }

    // 5. Load-to-load forwarding and ALU `[rsp+disp]` forwarding across straight-line sequences.
    {
        // Repeated reload of `[rsp+8]` into `r10` (deleted) and `rdi` (forwarded from `r10`) across `rorx`.
        const load_fwd_in = [_]u8{
            0x4c, 0x8b, 0x54, 0x24, 0x08, // mov r10, [rsp+8]
            0xc4, 0xc3, 0x7b, 0xf0, 0xf2, 0x07, // rorx esi, r10d, 7
            0x4c, 0x8b, 0x54, 0x24, 0x08, // mov r10, [rsp+8] (redundant -> deleted)
            0xc4, 0xc3, 0x7b, 0xf0, 0xfa, 0x12, // rorx edi, r10d, 18
            0x48, 0x31, 0xfe, // xor rsi, rdi
            0x48, 0x8b, 0x7c, 0x24, 0x08, // mov rdi, [rsp+8] (forwarded -> mov rdi, r10)
            0xc3,
        };
        const load_fwd_want = [_]u8{
            0x4c, 0x8b, 0x54, 0x24, 0x08,
            0xc4, 0xc3, 0x7b, 0xf0, 0xf2,
            0x07, 0xc4, 0xc3, 0x7b, 0xf0,
            0xfa, 0x12, 0x48, 0x31, 0xfe,
            0x4c, 0x89, 0xd7, // mov rdi, r10
            0xc3,
        };
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, &load_fwd_in);
        try optimize(arena.allocator(), a, &buf, .{ .bmi2 = true }, .strict, .{});
        try testing.expectEqualSlices(u8, &load_fwd_want, buf.items);

        // Store followed by memory-operand `add`/`or`/`and`/`sub`/`xor r64, [rsp+8]` forwards to 3-byte reg-reg ALU.
        for ([_]struct { mem_op: u8, reg_op: u8 }{
            .{ .mem_op = 0x03, .reg_op = 0x01 },
            .{ .mem_op = 0x0b, .reg_op = 0x09 },
            .{ .mem_op = 0x23, .reg_op = 0x21 },
            .{ .mem_op = 0x2b, .reg_op = 0x29 },
            .{ .mem_op = 0x33, .reg_op = 0x31 },
        }) |case| {
            var alu_buf: ArrayListUnmanaged(u8) = .empty;
            defer alu_buf.deinit(a);
            try alu_buf.appendSlice(a, &.{
                0x48, 0x89, 0x44, 0x24, 0x08, // mov [rsp+8], rax
                0x48, case.mem_op, 0x5c, 0x24, 0x08, // op rbx, [rsp+8]
                0xc3,
            });
            try optimize(arena.allocator(), a, &alu_buf, .{}, .strict, .{});
            try testing.expectEqualSlices(u8, &.{
                0x48, 0x89, 0x44, 0x24, 0x08,
                0x48, case.reg_op, 0xc3, // op rbx, rax
                0xc3,
            }, alu_buf.items);
        }
    }
}

test "x86 peephole forwards rsp loads and cmp across jcc fallthrough while preserving pre-jcc stores" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive: redundant self-reload deleted and cross-reg reload forwarded across `jcc` fallthrough.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 0x28);
        try x86.enc.storeRsp64(&code, a, .rsi, 0x20); // mov [rsp+0x20], rsi
        try x86.enc.cmpReg64(&code, a, .rdi, .rdx);
        try x86.enc.jccRel32(&code, a, .ae, 0);
        const jae_end = code.items.len;
        try x86.enc.loadRsp64(&code, a, .rsi, 0x20); // redundant -> deleted
        try x86.enc.loadRsp64(&code, a, .rax, 0x20); // forwarded -> mov rax, rsi
        try x86.enc.addReg64(&code, a, .rax, .rdi);
        try x86.enc.addImm64(&code, a, .rsp, 0x28);
        try x86.enc.ret(&code, a);
        const cold_off: u32 = @intCast(code.items.len);
        try image.patch(&code, jae_end, cold_off);
        try x86.enc.loadRsp64(&code, a, .rax, 0x20); // taken target reads [rsp+0x20]
        try x86.enc.addImm64(&code, a, .rsp, 0x28);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        // Fallthrough reloads (`mov rsi, [rsp+0x20]` = `48 8b 74 24 20`, `mov rax, [rsp+0x20]` = `48 8b 44 24 20`)
        // and the single-predecessor taken-target reload are all eliminated/forwarded; the pre-jcc store stays.
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x8b\x74\x24\x20"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x8b\x44\x24\x20"));
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x48\x89\x74\x24\x20"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0x28);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 45), run(5, 40, 10)); // fallthrough: 40 + 5
            try testing.expectEqual(@as(u64, 40), run(10, 40, 10)); // taken: loads [rsp+0x20] = 40
        }
    }

    // 2. Positive: `cmp r64, [rsp+disp]` (`0x3b`) and `cmp [rsp+disp], r64` (`0x39`), covering
    //    both `0x48` (low reg) and `0x4c` (high reg) REX prefixes and zero/disp8 stack offsets across `jcc`.
    for ([_]struct { mem_on_lhs: bool, high_reg: bool, disp: i32 }{
        .{ .mem_on_lhs = false, .high_reg = false, .disp = 0x08 },
        .{ .mem_on_lhs = true, .high_reg = false, .disp = 0x08 },
        .{ .mem_on_lhs = false, .high_reg = true, .disp = 0x00 },
        .{ .mem_on_lhs = true, .high_reg = true, .disp = 0x00 },
    }) |tc| {
        const cmp_reg: x86.Reg = if (tc.high_reg) .r8 else .rdi;
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 0x18);
        try x86.enc.storeRsp64(&code, a, .r9, tc.disp); // mov [rsp+disp], r9
        try x86.enc.testReg64(&code, a, .rdx, .rdx);
        try x86.enc.jccRel32(&code, a, .e, 0);
        const jz_end = code.items.len;
        if (tc.mem_on_lhs) {
            try x86.enc.cmpMemBase64(&code, a, .rsp, tc.disp, cmp_reg); // cmp [rsp+disp], r -> cmp r9, r
        } else {
            try x86.enc.cmpBase64(&code, a, cmp_reg, .rsp, tc.disp); // cmp r, [rsp+disp] -> cmp r, r9
        }
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.setccReg(&code, a, .b, .rax);
        try x86.enc.addImm64(&code, a, .rsp, 0x18);
        try x86.enc.ret(&code, a);
        const cold_off: u32 = @intCast(code.items.len);
        try image.patch(&code, jz_end, cold_off);
        try x86.enc.movImm32(&code, a, .rax, 99);
        try x86.enc.addImm64(&code, a, .rsp, 0x18);
        try x86.enc.ret(&code, a);
        const before_len = code.items.len;
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        // Memory-operand `cmp` (`[rsp+disp]`) was shortened to 3-byte reg-reg `cmp` (`0x39`), plus `je rel32 -> rel8`.
        try testing.expect(code.items.len < before_len - 4);
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x39\x7c\x24\x08"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x3b\x7c\x24\x08"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4c\x39\x04\x24"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4c\x3b\x04\x24"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0x18);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(
                *const fn (u64, u64, u64, u64, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
                0,
            );
            for ([_][2]u64{ .{ 3, 7 }, .{ 7, 7 }, .{ 9, 7 } }) |pair| {
                const want: u64 = @intFromBool(if (tc.mem_on_lhs) pair[1] < pair[0] else pair[0] < pair[1]);
                const got = if (tc.high_reg) run(0, 0, 1, 0, pair[0], pair[1]) else run(pair[0], 0, 1, 0, 0, pair[1]);
                try testing.expectEqual(want, got);
            }
            try testing.expectEqual(@as(u64, 99), run(3, 0, 0, 0, 3, 7));
        }
    }

    // 3. Negative 1: store before `jcc` is NOT deleted as dead even if overwritten on fallthrough.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 0x18);
        try x86.enc.storeRsp64(&code, a, .rdi, 0x08); // mov [rsp+8], rdi (MUST stay!)
        try x86.enc.testReg64(&code, a, .rdx, .rdx);
        try x86.enc.jccRel32(&code, a, .ne, 0);
        const jne_end = code.items.len;
        try x86.enc.storeRsp64(&code, a, .rsi, 0x08); // overwrites [rsp+8] on fallthrough
        try x86.enc.loadRsp64(&code, a, .rax, 0x08);
        try x86.enc.addImm64(&code, a, .rsp, 0x18);
        try x86.enc.ret(&code, a);
        const taken_off: u32 = @intCast(code.items.len);
        try image.patch(&code, jne_end, taken_off);
        try x86.enc.loadRsp64(&code, a, .rax, 0x08); // reads pre-jcc store!
        try x86.enc.addImm64(&code, a, .rsp, 0x18);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x48\x89\x7c\x24\x08"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0x18);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 22), run(11, 22, 0)); // fallthrough
            try testing.expectEqual(@as(u64, 11), run(11, 22, 1)); // taken -> reads [rsp+8] = 11
        }
    }

    // 4. Negative 2: fallthrough instruction that is also a jump target (`incoming != 0`) resets table.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.testReg64(&code, a, .rdx, .rdx);
        try x86.enc.jccRel32(&code, a, .ne, 0);
        const jmp_merge = code.items.len;
        try x86.enc.storeRsp64(&code, a, .rdi, 0x08);
        try x86.enc.testReg64(&code, a, .rsi, .rsi);
        try x86.enc.jccRel32(&code, a, .e, 0);
        const jz_cold = code.items.len;
        const merge_off: u32 = @intCast(code.items.len);
        try image.patch(&code, jmp_merge, merge_off);
        try x86.enc.loadRsp64(&code, a, .rax, 0x08); // incoming != 0 -> MUST stay load!
        try x86.enc.ret(&code, a);
        const cold_off: u32 = @intCast(code.items.len);
        try image.patch(&code, jz_cold, cold_off);
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x48\x8b\x44\x24\x08"));
    }

    // 5. Negative 3: non-`jcc` boundaries (`jmp`, `ret`) still reset the table.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.testReg64(&code, a, .rsi, .rsi);
        try x86.enc.jccRel32(&code, a, .e, 0);
        const jz_target = code.items.len;
        try x86.enc.storeRsp64(&code, a, .rdi, 0x08);
        try x86.enc.jmpRel32(&code, a, 0);
        const jmp_done = code.items.len;
        const target_off: u32 = @intCast(code.items.len);
        try image.patch(&code, jz_target, target_off);
        try x86.enc.loadRsp64(&code, a, .rax, 0x08); // preceded by `jmp` (and jump target) -> MUST stay load!
        try x86.enc.ret(&code, a);
        const done_off: u32 = @intCast(code.items.len);
        try image.patch(&code, jmp_done, done_off);
        try x86.enc.movImm32(&code, a, .rax, 1);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x48\x8b\x44\x24\x08"));
    }
}

test "x86 peephole compacts mov r32/r64, 0 to xor r32, r32 only when status flags are dead" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive cases: low reg, high reg (`r8..r15`), 10-byte `mov r64, 0`, and before flag-clobbering `cmp`.
    const compact_cases = [_]struct { input: []const u8, expected: []const u8 }{
        .{ .input = &.{ 0xb8, 0x00, 0x00, 0x00, 0x00, 0xc3 }, .expected = &.{ 0x31, 0xc0, 0xc3 } },
        .{ .input = &.{ 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0xc3 }, .expected = &.{ 0x45, 0x31, 0xc0, 0xc3 } },
        .{
            .input = &.{ 0x41, 0xbf, 0x00, 0x00, 0x00, 0x00, 0x4c, 0x01, 0xf8, 0xc3 },
            .expected = &.{ 0x45, 0x31, 0xff, 0x4c, 0x01, 0xf8, 0xc3 },
        },
        .{
            .input = &.{ 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xc3 },
            .expected = &.{ 0x31, 0xc0, 0xc3 },
        },
        .{
            .input = &.{ 0xb8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x39, 0xf7, 0x0f, 0x94, 0xc0, 0xc3 },
            .expected = &.{ 0x31, 0xc0, 0x48, 0x39, 0xf7, 0x0f, 0x94, 0xc0, 0xc3 },
        },
        // Hoist `mov reg, 0` ahead of non-reading `cmp rdi, rsi` as `xor reg32, reg32`.
        .{
            .input = &.{ 0x48, 0x39, 0xf7, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x94, 0xc0, 0xc3 },
            .expected = &.{ 0x31, 0xc0, 0x48, 0x39, 0xf7, 0x0f, 0x94, 0xc0, 0xc3 },
        },
        .{
            .input = &.{ 0x48, 0x39, 0xf7, 0x41, 0xba, 0x00, 0x00, 0x00, 0x00, 0x49, 0x0f, 0x44, 0xc2, 0xc3 },
            .expected = &.{ 0x45, 0x31, 0xd2, 0x48, 0x39, 0xf7, 0x49, 0x0f, 0x44, 0xc2, 0xc3 },
        },
        .{
            .input = &.{
                0x48, 0x39, 0xf7, 0xb8, 0x00, 0x00, 0x00, 0x00,
                0x74, 0x05, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3,
            },
            .expected = &.{
                0x31, 0xc0, 0x48, 0x39, 0xf7, 0x74, 0x05, 0xb8,
                0x01, 0x00, 0x00, 0x00, 0xc3,
            },
        },
        .{
            .input = &.{
                0x48, 0x39, 0xf7, 0xb8, 0x00, 0x00, 0x00, 0x00, 0xb9,
                0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, 0x44, 0xc1, 0xc3,
            },
            .expected = &.{
                0x31, 0xc0, 0x31, 0xc9, 0x48, 0x39, 0xf7, 0x48, 0x0f, 0x44, 0xc1, 0xc3,
            },
        },
    };
    for (compact_cases) |case| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, case.input);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, case.expected, buf.items);
    }

    // 2. Negative guards: flags live and `prev` reads the zeroed reg, writes a GPR (`add`), is `int3`, or non-zero.
    const preserve = [_][]const u8{
        // cmp rdi, rsi; mov edi, 0; sete dil; ret (`cmp` reads `rdi` -> cannot hoist)
        &.{ 0x48, 0x39, 0xf7, 0xbf, 0x00, 0x00, 0x00, 0x00, 0x40, 0x0f, 0x94, 0xc7, 0xc3 },
        // add rdi, rsi; mov eax, 0; sete al; ret (`add` writes `rdi` -> cannot hoist)
        &.{ 0x48, 0x01, 0xf7, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x94, 0xc0, 0xc3 },
        // int3; mov eax, 0; sete al; ret (`int3` blocks hoisting; flags live for `sete`)
        &.{ 0xcc, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x94, 0xc0, 0xc3 },
        // Non-zero immediate `mov eax, 1; ret`.
        &.{ 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3 },
    };
    for (preserve) |seq| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, seq);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, seq, buf.items);
    }

    // 3. SysV + Win64 JIT execution: verify compacted `xor r8d, r8d` zeroes all 64 bits and preserved `mov $0`
    //    leaves flags intact for `sete`.
    if (comptime @import("builtin").cpu.arch == .x86_64) {
        {
            var code: ArrayListUnmanaged(u8) = .empty;
            defer code.deinit(a);
            // mov r8d, 0 (-> xor r8d, r8d); mov rax, r8; ret
            try code.appendSlice(a, &.{ 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0xc3 });
            try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
            try testing.expect(mem.find(u8, code.items, "\x45\x31\xc0") != null);
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run_sysv = try loaded.getFn(
                *const fn (u64, u64, u64, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64,
                0,
            );
            try testing.expectEqual(@as(u64, 0), run_sysv(1, 2, 3, 4, math.maxInt(u64)));
            const run_w64 = try loaded.getFn(
                *const fn (u64, u64, u64) callconv(.{ .x86_64_win = .{} }) u64,
                0,
            );
            try testing.expectEqual(@as(u64, 0), run_w64(1, 2, math.maxInt(u64)));
        }
        {
            // cmp rdi, rsi; mov eax, 0; sete al; ret -> xor eax, eax; cmp rdi, rsi; sete al; ret
            var code: ArrayListUnmanaged(u8) = .empty;
            defer code.deinit(a);
            try code.appendSlice(a, compact_cases[5].input);
            try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
            try testing.expectEqualSlices(u8, compact_cases[5].expected, code.items);
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run_eq = try loaded.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 1), run_eq(7, 7));
            try testing.expectEqual(@as(u64, 0), run_eq(7, 8));
        }
    }
}

test "x86 peephole outlines marked cold blocks and preserves jump table offsets across relaxation" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Marked cold block ending in `ret` inside a hot branch is outlined to tail and guarding `jcc` inverted.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        // 0: cmp rdi, 0 (4 bytes); 4: jne +6 (to hot @ 12); 6: mov eax, 99 (5 bytes); 11: ret (1 byte)
        // 12: mov eax, 1 (5 bytes); 17: ret (1 byte)
        try code.appendSlice(a, &.{
            0x48, 0x83, 0xff, 0x00,
            0x75, 0x06, 0xb8, 0x63,
            0x00, 0x00, 0x00, 0xc3,
            0xb8, 0x01, 0x00, 0x00,
            0x00, 0xc3,
        });
        const cold = [_]ColdBlock{.{ .start_off = 6, .end_off = 12 }};
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .cold_blocks = &cold });
        // Hot `mov eax, 1` must now precede cold `mov eax, 99`!
        const hot_pos = mem.find(u8, code.items, "\xb8\x01\x00\x00\x00").?;
        const cold_pos = mem.find(u8, code.items, "\xb8\x63\x00\x00\x00").?;
        try testing.expect(hot_pos < cold_pos);
        // Guarding branch must be inverted to `je` (`0x74`), falling through directly to hot path.
        try testing.expect(mem.find(u8, code.items, "\x74") != null);
    }

    // 2. Jump table with long `ja rel32` + dead `jmp` + `mov r, r` compaction updates `lea` and table offsets cleanly.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.movReg64(&code, a, .rax, .rdi); // 0..3
        try x86.enc.movReg64(&code, a, .rax, .rax); // 3..6 (identity move deleted by peephole!)
        try x86.enc.cmpImm64(&code, a, .rax, 1); // 6..10
        try x86.enc.jccRel32(&code, a, .a, 0); // 10..16
        const ja_end = code.items.len;
        const lea_off: u32 = @intCast(code.items.len);
        try x86.enc.leaRipRel32(&code, a, .r10, 0); // 16..23
        try x86.enc.loadSextIndexed32(&code, a, .rax, .r10, .rax, .x4, 0);
        try x86.enc.addReg64(&code, a, .r10, .rax);
        const jmp_off: u32 = @intCast(code.items.len);
        try x86.enc.jmpReg64(&code, a, .r10);
        const def_off: u32 = @intCast(code.items.len);
        try image.patch(&code, ja_end, def_off);
        try x86.enc.movImm32(&code, a, .rax, 99);
        try x86.enc.ret(&code, a);
        const arm0_off: u32 = @intCast(code.items.len);
        try x86.enc.movImm32(&code, a, .rax, 10);
        try x86.enc.ret(&code, a);
        const arm1_off: u32 = @intCast(code.items.len);
        try x86.enc.movImm32(&code, a, .rax, 20);
        try x86.enc.ret(&code, a);
        const code_end: u32 = @intCast(code.items.len);
        while (code.items.len % 4 != 0) try code.append(a, 0xcc);
        const table_off: u32 = @intCast(code.items.len);
        try image.patch(&code, lea_off + 7, table_off);
        const targets = [_]u32{ arm0_off, arm1_off };
        for (targets) |t_off| {
            var raw: [4]u8 = undefined;
            mem.writeInt(i32, &raw, @intCast(@as(i64, t_off) - @as(i64, table_off)), .little);
            try code.appendSlice(a, &raw);
        }
        const jts = [_]JumpTable{.{
            .lea_off = lea_off,
            .jmp_off = jmp_off,
            .table_off = table_off,
            .targets = &targets,
        }};
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{
            .jump_tables = &jts,
            .code_end = code_end,
        });
        // Identity move deleted and `ja rel32` compacted to `ja rel8` (`0x77`).
        try testing.expect(mem.find(u8, code.items, "\x77") != null);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run_jt = try loaded.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 10), run_jt(0));
            try testing.expectEqual(@as(u64, 20), run_jt(1));
            try testing.expectEqual(@as(u64, 99), run_jt(2));
            try testing.expectEqual(@as(u64, 99), run_jt(math.maxInt(u64)));
        }
    }
    // 5. Exhaustive jump table (no `cmp + ja` bounds guard, low and high SIB index regs) preserves table targets.
    for ([_]x86.Reg{ .rdi, .r8, .r12 }) |idx_reg| {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        if (idx_reg == .r12) try x86.enc.pushReg(&code, a, .r12);
        if (idx_reg != .rdi) try x86.enc.movReg64(&code, a, idx_reg, .rdi);
        try x86.enc.andImm32(&code, a, idx_reg, 1);
        try x86.enc.movReg64(&code, a, idx_reg, idx_reg); // identity move deleted by peephole!
        const lea_off: u32 = @intCast(code.items.len);
        try x86.enc.leaRipRel32(&code, a, .r10, 0);
        try x86.enc.loadSextIndexed32(&code, a, .rax, .r10, idx_reg, .x4, 0);
        try x86.enc.addReg64(&code, a, .r10, .rax);
        const jmp_off: u32 = @intCast(code.items.len);
        try x86.enc.jmpReg64(&code, a, .r10);
        const arm0_off: u32 = @intCast(code.items.len);
        try x86.enc.movImm32(&code, a, .rax, 31);
        if (idx_reg == .r12) try x86.enc.popReg(&code, a, .r12);
        try x86.enc.ret(&code, a);
        const arm1_off: u32 = @intCast(code.items.len);
        try x86.enc.movImm32(&code, a, .rax, 42);
        if (idx_reg == .r12) try x86.enc.popReg(&code, a, .r12);
        try x86.enc.ret(&code, a);
        const code_end: u32 = @intCast(code.items.len);
        while (code.items.len % 4 != 0) try code.append(a, 0xcc);
        const table_off: u32 = @intCast(code.items.len);
        try image.patch(&code, lea_off + 7, table_off);
        const targets = [_]u32{ arm0_off, arm1_off };
        for (targets) |t_off| {
            var raw: [4]u8 = undefined;
            mem.writeInt(i32, &raw, @intCast(@as(i64, t_off) - @as(i64, table_off)), .little);
            try code.appendSlice(a, &raw);
        }
        const jts = [_]JumpTable{.{
            .lea_off = lea_off,
            .jmp_off = jmp_off,
            .table_off = table_off,
            .targets = &targets,
        }};
        const before_len = code.items.len;
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{
            .jump_tables = &jts,
            .code_end = code_end,
        });
        try testing.expect(code.items.len < before_len);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run_jt = try loaded.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 31), run_jt(0));
            try testing.expectEqual(@as(u64, 42), run_jt(1));
            try testing.expectEqual(@as(u64, 31), run_jt(100));
            try testing.expectEqual(@as(u64, 42), run_jt(101));
        }
    }
}

test "x86 peephole redundantTestPass handles BMI1/BMI2 ZSF-only flags and adc/sbb flag reads" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. `blsr rax, rdi; test rax, rax; jz +1; ret` -> `test` deleted (ZF valid).
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.blsrReg64(&code, a, .rax, .rdi);
        try x86.enc.testReg64(&code, a, .rax, .rax);
        try x86.enc.jccRel8(&code, a, .e, 0);
        try x86.enc.ret(&code, a);
        const before = code.items.len;
        try optimize(arena.allocator(), a, &code, .{ .bmi1 = true }, .strict, .{});
        try testing.expectEqual(before - 3, code.items.len);
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x85\xc0"));
    }

    // 2. `blsr rax, rdi; test rax, rax; jp +1; ret` -> `test` MUST stay (BMI1 leaves PF undefined).
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.blsrReg64(&code, a, .rax, .rdi);
        try x86.enc.testReg64(&code, a, .rax, .rax);
        try x86.enc.jccRel8(&code, a, .p, 0);
        try x86.enc.ret(&code, a);
        const before = code.items.len;
        try optimize(arena.allocator(), a, &code, .{ .bmi1 = true }, .strict, .{});
        try testing.expectEqual(before, code.items.len);
    }

    // 3. `bzhi rax, rdi, rsi; test rax, rax; jns +1; ret` -> `test` deleted (SF valid),
    //    while `jb` (CF) MUST keep `test`.
    for ([_]struct { cc: x86.enc.Cond, drop: bool }{
        .{ .cc = .ns, .drop = true },
        .{ .cc = .b, .drop = false },
    }) |tc| {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.bzhiReg64(&code, a, .rax, .rdi, .rsi);
        try x86.enc.testReg64(&code, a, .rax, .rax);
        try x86.enc.jccRel8(&code, a, tc.cc, 0);
        try x86.enc.ret(&code, a);
        const before = code.items.len;
        try optimize(arena.allocator(), a, &code, .{ .bmi2 = true }, .strict, .{});
        try testing.expectEqual(if (tc.drop) before - 3 else before, code.items.len);
    }

    // 4. `add rax, rdi; test rax, rax; adc rdx, rsi; ret` -> `test` MUST NOT be dropped before `adc` (CF!).
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.addReg64(&code, a, .rax, .rdi);
        try x86.enc.testReg64(&code, a, .rax, .rax);
        try x86.enc.adcReg64(&code, a, .rdx, .rsi);
        try x86.enc.ret(&code, a);
        const before = code.items.len;
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(before, code.items.len);
    }

    // 5. `add rax, rdi; adc rdx, rsi; test rdx, rdx; jz +0; ret` -> `test` after `adc` deleted.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.addReg64(&code, a, .rax, .rdi);
        try x86.enc.adcReg64(&code, a, .rdx, .rsi);
        try x86.enc.testReg64(&code, a, .rdx, .rdx);
        try x86.enc.jccRel8(&code, a, .e, 0);
        try x86.enc.ret(&code, a);
        const before = code.items.len;
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(before - 3, code.items.len);
    }
}

test "x86 peephole forwards and deletes dead epilogue rsp stores including immediates and block-entry stores" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Register + positive/negative imm32 stores into [rsp+0/+8/+16] forwarded and deleted at epilogue `add rsp, 24;
    //    ret`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 24);
        try x86.enc.storeRsp64(&code, a, .rdi, 0);
        try x86.enc.storeImmBase64(&code, a, .rsp, 8, -7);
        try x86.enc.storeImmBase64(&code, a, .rsp, 16, 42);
        try x86.enc.loadRsp64(&code, a, .rax, 0);
        try x86.enc.loadRsp64(&code, a, .rdx, 8);
        try x86.enc.loadRsp64(&code, a, .rcx, 16);
        try x86.enc.addReg64(&code, a, .rax, .rdx);
        try x86.enc.addReg64(&code, a, .rax, .rcx);
        try x86.enc.addImm64(&code, a, .rsp, 24);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        // None of the three dead [rsp+disp] stores (opcode 0x89 / 0xc7) should remain.
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\xc7\x44\x24"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x89\x3c\x24"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 24);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 100 - 7 + 42), run(100));
        }
    }

    // 2. Pending store at a jump target (`incoming != 0`) is tracked and deleted cleanly at epilogue.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 16);
        try x86.enc.testReg64(&code, a, .rdi, .rdi);
        try x86.enc.jccRel32(&code, a, .e, 0);
        const jz_end = code.items.len;
        try x86.enc.movReg64(&code, a, .rax, .rdi);
        try x86.enc.addImm64(&code, a, .rsp, 16);
        try x86.enc.ret(&code, a);
        const target_off: u32 = @intCast(code.items.len);
        try image.patch(&code, jz_end, target_off);
        try x86.enc.storeImmBase64(&code, a, .rsp, 0, 0); // block-entry dead store!
        try x86.enc.movImm32(&code, a, .rax, 9);
        try x86.enc.addImm64(&code, a, .rsp, 16);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\xc7\x04\x24"));
    }

    // 3. Negative control: store outside `[0, frame_add)` (caller stack) MUST stay alive.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 16);
        try x86.enc.storeRsp64(&code, a, .rdi, 24);
        try x86.enc.addImm64(&code, a, .rsp, 16);
        try x86.enc.ret(&code, a);
        const before = code.items.len;
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(before, code.items.len);
    }
}

test "x86 peephole redundantCmpPass eliminates identical/swapped cmp and controlFlow threads trampolines" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Swapped `cmp rsi, rdi` after `cmp rdi, rsi` drops the second `cmp` and flips
    //    `setbe`/`cmovbe` -> `setae`/`cmovae`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.cmpReg64(&code, a, .rdi, .rsi); // rdi - rsi
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.setccReg(&code, a, .b, .rax); // rdi < rsi
        try x86.enc.cmpReg64(&code, a, .rsi, .rdi); // rsi - rdi (redundant swapped!)
        try x86.enc.movImm32(&code, a, .rcx, 0);
        try x86.enc.setccReg(&code, a, .be, .rcx); // rsi <= rdi  <=> rdi >= rsi (.ae)
        try x86.enc.movReg64(&code, a, .rdx, .rdi);
        try x86.enc.cmovReg64(&code, a, .be, .rdx, .rsi);
        try x86.enc.addReg64(&code, a, .rax, .rcx);
        try x86.enc.addReg64(&code, a, .rax, .rdx);
        try x86.enc.ret(&code, a);
        const before = code.items.len;
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(before - 6, code.items.len);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            for ([_][2]u64{ .{ 3, 5 }, .{ 5, 5 }, .{ 9, 5 }, .{ 0, math.maxInt(u64) } }) |pair| {
                const want: u64 = @as(u64, @intFromBool(pair[0] < pair[1])) +%
                    @as(u64, @intFromBool(pair[1] <= pair[0])) +%
                    (if (pair[1] <= pair[0]) pair[1] else pair[0]);
                try testing.expectEqual(want, run(pair[0], pair[1]));
            }
        }
    }

    // 2. Negative control: swapped `cmp` feeding `sbb` (reads raw CF) MUST NOT be eliminated.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.cmpReg64(&code, a, .rdi, .rsi);
        try x86.enc.cmpReg64(&code, a, .rsi, .rdi);
        try x86.enc.sbbImm8(&code, a, .rax, 0);
        try x86.enc.ret(&code, a);
        const before = code.items.len;
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(before, code.items.len);
    }

    // 3. Negative control: clobbering an operand register between identical `cmp`s MUST keep the second `cmp`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.cmpReg64(&code, a, .rdi, .rsi);
        try x86.enc.movReg64(&code, a, .rdi, .rdx);
        try x86.enc.cmpReg64(&code, a, .rdi, .rsi);
        try x86.enc.setccReg(&code, a, .e, .rax);
        try x86.enc.ret(&code, a);
        const before = code.items.len;
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(before, code.items.len);
    }

    // 4. Jump-to-jump trampoline threading: `je A; jmp B; A: jmp C` -> `je C; jmp B`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.testReg64(&code, a, .rdi, .rdi);
        try x86.enc.jccRel32(&code, a, .e, 0);
        const je_end = code.items.len;
        try x86.enc.jmpRel32(&code, a, 0);
        const jmp_b_end = code.items.len;
        const label_a: u32 = @intCast(code.items.len);
        try image.patch(&code, je_end, label_a);
        try x86.enc.jmpRel32(&code, a, 0);
        const jmp_c_end = code.items.len;
        const label_b: u32 = @intCast(code.items.len);
        try image.patch(&code, jmp_b_end, label_b);
        try x86.enc.movImm32(&code, a, .rax, 1);
        try x86.enc.ret(&code, a);
        const label_c: u32 = @intCast(code.items.len);
        try image.patch(&code, jmp_c_end, label_c);
        try x86.enc.movImm32(&code, a, .rax, 2);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        // Trampoline `A: jmp C` is threaded out and deleted; only 0 unconditional `jmp`s remain after branch inversion.
        try testing.expectEqual(@as(usize, 0), mem.countScalar(u8, code.items, 0xeb));
        try testing.expectEqual(@as(usize, 0), mem.countScalar(u8, code.items, 0xe9));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 2), run(0));
            try testing.expectEqual(@as(u64, 1), run(7));
        }
    }
}

test "x86 peephole cold-tail splitting forces rel32 across split, skips micro/jt tails, and sinks decoupled chunks" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Hot -> Cold `jcc` and Cold -> Hot rejoin `jmp` both widen to rel32 and record split_branches,
    //    while hot-internal and cold-internal branches stay short rel8.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        // 0: test rdi, rdi; je cold_1; hot_rejoin: mov rax, rdi; add rax, 1; ret
        try x86.enc.testReg64(&code, a, .rdi, .rdi);
        const je_pos = code.items.len;
        try x86.enc.jccRel32(&code, a, .e, 0);
        const hot_rejoin: u32 = @intCast(code.items.len);
        try x86.enc.movReg64(&code, a, .rax, .rdi);
        try x86.enc.addImm64(&code, a, .rax, 1);
        try x86.enc.ret(&code, a);
        const cold_start: u32 = @intCast(code.items.len);
        try image.patch(&code, je_pos + 6, cold_start);
        // Cold multi-block tail: test rsi, rsi; jnz cold_2; mov edi, 10; jmp hot_rejoin; cold_2: mov eax, 99; ret
        try x86.enc.testReg64(&code, a, .rsi, .rsi);
        const jnz_pos = code.items.len;
        try x86.enc.jccRel32(&code, a, .ne, 0);
        try x86.enc.movImm32(&code, a, .rdi, 10);
        const jmp_hot_pos = code.items.len;
        try x86.enc.jmpRel32(&code, a, 0);
        const cold_2: u32 = @intCast(code.items.len);
        try image.patch(&code, jnz_pos + 6, cold_2);
        try x86.enc.movImm32(&code, a, .rax, 99);
        try x86.enc.ret(&code, a);
        try image.patch(&code, jmp_hot_pos + 5, hot_rejoin);

        const cold = [_]ColdBlock{.{ .start_off = cold_start, .end_off = @intCast(code.items.len) }};
        var branches: ArrayListUnmanaged(image.SplitBranch) = .empty;
        defer branches.deinit(a);
        var split: ColdSplit = .{ .branches = &branches };
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{
            .cold_blocks = &cold,
            .split_cold = &split,
        });
        try testing.expect(split.offset > 0 and split.offset < code.items.len);
        // Exactly 2 cross-split branches: Hot->Cold `je rel32` and Cold->Hot `jmp rel32`.
        try testing.expectEqual(@as(usize, 2), branches.items.len);
        try testing.expect(branches.items[0].disp_off < split.offset and branches.items[0].target_off >= split.offset);
        try testing.expect(branches.items[1].disp_off >= split.offset and branches.items[1].target_off < split.offset);
        // Cold-internal `jnz cold_2` stayed compact 2-byte `rel8` (`0x75`).
        try testing.expect(mem.find(u8, code.items[split.offset..], "\x75") != null);
    }

    // 2. Micro 2-byte `ud2` cold tail (2 <= 4-byte jcc widening cost) MUST NOT split.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.testReg64(&code, a, .rdi, .rdi);
        const je_pos = code.items.len;
        try x86.enc.jccRel32(&code, a, .e, 0);
        try x86.enc.movReg64(&code, a, .rax, .rdi);
        try x86.enc.ret(&code, a);
        const ud2_off: u32 = @intCast(code.items.len);
        try image.patch(&code, je_pos + 6, ud2_off);
        try code.appendSlice(a, &.{ 0x0f, 0x0b }); // ud2

        const cold = [_]ColdBlock{.{ .start_off = ud2_off, .end_off = @intCast(code.items.len) }};
        var branches: ArrayListUnmanaged(image.SplitBranch) = .empty;
        defer branches.deinit(a);
        var split: ColdSplit = .{ .branches = &branches };
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{
            .cold_blocks = &cold,
            .split_cold = &split,
        });
        try testing.expectEqual(@as(u32, 0), split.offset);
        try testing.expectEqual(@as(usize, 0), branches.items.len);
    }

    // 3. Hot-coupled landing pad placed after a decoupled cold panic block:
    //    `sinkDecoupledColdChunks` moves the decoupled panic block past the landing pad so
    //    the landing pad stays in Hot (valid LSDA) while the decoupled panic block splits to Cold.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.testReg64(&code, a, .rdi, .rdi);
        const jz_panic = code.items.len;
        try x86.enc.jccRel32(&code, a, .e, 0);
        const hot_call = code.items.len;
        try code.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0 }); // call hot_callee
        const hot_call_ret: u32 = @intCast(code.items.len);
        try x86.enc.ret(&code, a);
        // Decoupled cold panic block (no landing pad) placed BEFORE the hot-call landing pad:
        const panic_off: u32 = @intCast(code.items.len);
        try image.patch(&code, jz_panic + 6, panic_off);
        try x86.enc.movImm32(&code, a, .rdi, 7);
        const panic_call = code.items.len;
        try code.appendSlice(a, &.{ 0xe8, 0, 0, 0, 0 }); // call panic_fn
        try code.appendSlice(a, &.{ 0x0f, 0x0b }); // ud2
        // Hot-coupled landing pad at the very end:
        const pad_off: u32 = @intCast(code.items.len);
        try x86.enc.movImm32(&code, a, .rax, 55);
        try x86.enc.ret(&code, a);

        var refs = [_]image.Relocation{
            .{ .call = .{ .word_idx = @intCast(hot_call + 1), .callee = 1 } },
            .{ .call = .{ .word_idx = @intCast(panic_call + 1), .callee = 2 } },
        };
        var landings = [_]common.Landing{
            .{ .returns = hot_call_ret, .pad = pad_off, .catches = true },
        };
        const cold = [_]ColdBlock{.{ .start_off = panic_off, .end_off = @intCast(code.items.len) }};
        var branches: ArrayListUnmanaged(image.SplitBranch) = .empty;
        defer branches.deinit(a);
        var split: ColdSplit = .{ .branches = &branches };
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{
            .refs = &refs,
            .landings = &landings,
            .cold_blocks = &cold,
            .split_cold = &split,
        });
        try testing.expect(split.offset > 0 and split.offset < code.items.len);
        // Hot landing stays entirely inside `[0..split.offset)`, while decoupled panic call moved to `[split.offset..)`.
        try testing.expect(landings[0].returns <= split.offset and landings[0].pad < split.offset);
        try testing.expect(refs[1].call.word_idx >= split.offset);
        try testing.expectEqual(@as(usize, 1), branches.items.len);
    }
}

test "x86 peephole cross-branch redundantCmpPass handles imm, 32-bit, rsp-mem, and single-pred targets" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive: 3-way `cmp r64, imm` + `cmp r32, imm` across `jcc` fallthrough drops the second `cmp`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.cmpImm64(&code, a, .rdi, 10);
        try x86.enc.jccRel32(&code, a, .l, 0);
        const jl_end = code.items.len;
        try x86.enc.cmpImm64(&code, a, .rdi, 10); // redundant!
        try x86.enc.jccRel32(&code, a, .e, 0);
        const je_end = code.items.len;
        try x86.enc.movImm32(&code, a, .rax, 1);
        try x86.enc.ret(&code, a);
        try image.patch(&code, jl_end, @intCast(code.items.len));
        try x86.enc.movImmAuto(&code, a, .rax, @bitCast(@as(i64, -1)));
        try x86.enc.ret(&code, a);
        try image.patch(&code, je_end, @intCast(code.items.len));
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x48\x83\xff\x0a"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (i64) callconv(.{ .x86_64_sysv = .{} }) i64, 0);
            try testing.expectEqual(@as(i64, -1), run(math.minInt(i64)));
            try testing.expectEqual(@as(i64, -1), run(9));
            try testing.expectEqual(@as(i64, 0), run(10));
            try testing.expectEqual(@as(i64, 1), run(11));
            try testing.expectEqual(@as(i64, 1), run(math.maxInt(i64)));
        }
    }

    // 2. Positive: 32-bit `cmp r32, imm` across `jcc` + 32-bit swapped `cmp r32, r32` + single-pred forward target.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.cmpImm32(&code, a, .r8, 31);
        try x86.enc.jccRel32(&code, a, .e, 0);
        const je_end = code.items.len;
        try x86.enc.cmpImm32(&code, a, .r8, 31); // redundant!
        try x86.enc.jccRel32(&code, a, .ae, 0);
        const jae_end = code.items.len;
        try x86.enc.movImm32(&code, a, .rax, 1);
        try x86.enc.ret(&code, a);
        try image.patch(&code, je_end, @intCast(code.items.len));
        try x86.enc.movImm32(&code, a, .rax, 2);
        try x86.enc.ret(&code, a);
        try image.patch(&code, jae_end, @intCast(code.items.len));
        try x86.enc.cmpImm32(&code, a, .r8, 31); // single-pred forward target -> redundant!
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.setccReg(&code, a, .a, .rax);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x41\x83\xf8\x1f"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run_w64 = try loaded.getFn(*const fn (u64, u64, u64) callconv(.{ .x86_64_win = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 1), run_w64(0, 0, 30));
            try testing.expectEqual(@as(u64, 2), run_w64(0, 0, 31));
            try testing.expectEqual(@as(u64, 1), run_w64(0, 0, 32));
        }
    }

    // 3. Positive: 32-bit swapped `cmp` and swapped 64-bit `cmp` before a join-point dead-flag sink (`test`).
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.cmpReg32(&code, a, .rdi, .rsi);
        try x86.enc.jccRel32(&code, a, .b, 0);
        const jb_end = code.items.len;
        try x86.enc.cmpReg32(&code, a, .rsi, .rdi); // swapped redundant!
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.setccReg(&code, a, .b, .rax); // rsi < rdi <=> rdi > rsi (.a)
        try x86.enc.jmpRel32(&code, a, 0);
        const jmp_join = code.items.len;
        try image.patch(&code, jb_end, @intCast(code.items.len));
        try x86.enc.movImm32(&code, a, .rax, 1);
        const join_off: u32 = @intCast(code.items.len);
        try image.patch(&code, jmp_join, join_off);
        try x86.enc.testReg64(&code, a, .rax, .rax); // join-point dead-flag sink!
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x39\xf7"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x39\xfe"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u32, u32) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 1), run(3, 5));
            try testing.expectEqual(@as(u64, 0), run(5, 5));
            try testing.expectEqual(@as(u64, 1), run(9, 5));
        }
    }

    // 4. Negative controls: unforwarded memory `cmp [rsp+8], rdi` and SP-updating `add rsp, 16` MUST keep both `cmp`s.
    {
        var mem_cmp: ArrayListUnmanaged(u8) = .empty;
        defer mem_cmp.deinit(a);
        try x86.enc.cmpMemBase64(&mem_cmp, a, .rsp, 8, .rdi);
        try x86.enc.jccRel8(&mem_cmp, a, .b, 10);
        try x86.enc.cmpMemBase64(&mem_cmp, a, .rsp, 8, .rdi);
        try x86.enc.movImm32(&mem_cmp, a, .rax, 0);
        try x86.enc.setccReg(&mem_cmp, a, .e, .rax);
        try x86.enc.ret(&mem_cmp, a);
        try optimize(arena.allocator(), a, &mem_cmp, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 2), mem.count(u8, mem_cmp.items, "\x48\x39\x7c\x24\x08"));

        var sp_clobber: ArrayListUnmanaged(u8) = .empty;
        defer sp_clobber.deinit(a);
        try x86.enc.cmpImm64(&sp_clobber, a, .rdi, 10);
        try x86.enc.addImm64(&sp_clobber, a, .rsp, 16);
        try x86.enc.cmpImm64(&sp_clobber, a, .rdi, 10);
        try x86.enc.movImm32(&sp_clobber, a, .rax, 0);
        try x86.enc.setccReg(&sp_clobber, a, .e, .rax);
        try x86.enc.ret(&sp_clobber, a);
        try optimize(arena.allocator(), a, &sp_clobber, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 2), mem.count(u8, sp_clobber.items, "\x48\x83\xff\x0a"));
    }

    // 5. Negative controls: multi-predecessor join block and 64-bit vs 32-bit width mismatch MUST keep `cmp`.
    {
        var join_code: ArrayListUnmanaged(u8) = .empty;
        defer join_code.deinit(a);
        try x86.enc.testReg64(&join_code, a, .rdx, .rdx);
        try x86.enc.jccRel32(&join_code, a, .ne, 0);
        const jne_join = join_code.items.len;
        try x86.enc.cmpImm64(&join_code, a, .rdi, 10);
        try x86.enc.jccRel32(&join_code, a, .l, 0);
        const jl_end = join_code.items.len;
        try image.patch(&join_code, jne_join, @intCast(join_code.items.len));
        try x86.enc.cmpImm64(&join_code, a, .rdi, 10); // multi-pred join -> MUST stay!
        try x86.enc.movImm32(&join_code, a, .rax, 0);
        try x86.enc.setccReg(&join_code, a, .e, .rax);
        try x86.enc.ret(&join_code, a);
        try image.patch(&join_code, jl_end, @intCast(join_code.items.len));
        try x86.enc.movImm32(&join_code, a, .rax, 2);
        try x86.enc.ret(&join_code, a);
        try optimize(arena.allocator(), a, &join_code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 2), mem.count(u8, join_code.items, "\x48\x83\xff\x0a"));

        var mix: ArrayListUnmanaged(u8) = .empty;
        defer mix.deinit(a);
        try x86.enc.cmpImm64(&mix, a, .rdi, 10);
        try x86.enc.jccRel32(&mix, a, .e, 0);
        const je_mix = mix.items.len;
        try x86.enc.cmpImm32(&mix, a, .rdi, 10); // 32-bit vs 64-bit -> MUST stay!
        try x86.enc.movImm32(&mix, a, .rax, 0);
        try x86.enc.setccReg(&mix, a, .e, .rax);
        try x86.enc.ret(&mix, a);
        try image.patch(&mix, je_mix, @intCast(mix.items.len));
        try x86.enc.movImm32(&mix, a, .rax, 2);
        try x86.enc.ret(&mix, a);
        try optimize(arena.allocator(), a, &mix, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, mix.items, "\x48\x83\xff\x0a"));
        // 2 occurrences of `83 ff 0a`: one inside 64-bit `48 83 ff 0a` and one standalone 32-bit `83 ff 0a`.
        try testing.expectEqual(@as(usize, 2), mem.count(u8, mix.items, "\x83\xff\x0a"));
    }
}

test "x86 peephole setccFlagReusePass folds setcc+test+jcc/cmov and cascades with redundantCmpPass" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive cascade: `cmp rdi, rsi; mov r8d, 0; setl r8b; test r8, r8; jne L1; cmp rdi, rsi; je L2`
    //    collapses into `cmp rdi, rsi; jl L1; je L2` (deletes `mov 0`, `setl`, `test`, and 2nd `cmp`!).
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.cmpReg64(&code, a, .rdi, .rsi);
        try x86.enc.movImm32(&code, a, .r8, 0);
        try x86.enc.setccReg(&code, a, .l, .r8);
        try x86.enc.testReg64(&code, a, .r8, .r8);
        try x86.enc.jccRel32(&code, a, .ne, 0);
        const jne_end = code.items.len;
        try x86.enc.cmpReg64(&code, a, .rdi, .rsi);
        try x86.enc.jccRel32(&code, a, .e, 0);
        const je_end = code.items.len;
        try x86.enc.movImm32(&code, a, .rax, 1);
        try x86.enc.ret(&code, a);
        try image.patch(&code, jne_end, @intCast(code.items.len));
        try x86.enc.movImmAuto(&code, a, .rax, @bitCast(@as(i64, -1)));
        try x86.enc.ret(&code, a);
        try image.patch(&code, je_end, @intCast(code.items.len));
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x48\x39\xf7"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4d\x85\xc0"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x0f\x9c"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (i64, i64) callconv(.{ .x86_64_sysv = .{} }) i64, 0);
            try testing.expectEqual(@as(i64, -1), run(math.minInt(i64), math.maxInt(i64)));
            try testing.expectEqual(@as(i64, -1), run(-5, 3));
            try testing.expectEqual(@as(i64, 0), run(7, 7));
            try testing.expectEqual(@as(i64, 1), run(9, -2));
        }
    }

    // 2. Positive: `add + mov 0 + setb + test + cmovne` -> `add + cmovb` (deletes mov 0, setb, test).
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.movReg64(&code, a, .rax, .rdi);
        try x86.enc.addReg64(&code, a, .rax, .rsi);
        try x86.enc.movImm32(&code, a, .r8, 0);
        try x86.enc.setccReg(&code, a, .b, .r8);
        try x86.enc.testReg64(&code, a, .r8, .r8);
        try x86.enc.cmovReg64(&code, a, .ne, .rax, .rdx);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4d\x85\xc0"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x0f\x92"));
        try testing.expect(mem.find(u8, code.items, "\x48\x0f\x42\xc2") != null); // cmovb rax, rdx
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 15), run(7, 8, 99));
            try testing.expectEqual(@as(u64, 99), run(math.maxInt(u64), 1, 99));
        }
    }

    // 3. Positive: live `setcc` register preserves `mov 0; setb` while still deleting `test` and rewriting `je -> jae`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.cmpReg64(&code, a, .rdi, .rsi);
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.setccReg(&code, a, .b, .rax);
        try x86.enc.testReg64(&code, a, .rax, .rax);
        try x86.enc.jccRel32(&code, a, .e, 0);
        const je_end = code.items.len;
        try x86.enc.addImm64(&code, a, .rax, 10);
        try image.patch(&code, je_end, @intCast(code.items.len));
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x85\xc0"));
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x0f\x92\xc0")); // setb al kept (rax live!)
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 11), run(3, 5));
            try testing.expectEqual(@as(u64, 0), run(5, 5));
            try testing.expectEqual(@as(u64, 0), run(9, 5));
        }
    }

    // 4. Positive: `ucomisd` + `setb`/`seta` + `test` + `jne` preserves exact NaN semantics.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try code.appendSlice(a, &.{ 0x66, 0x0f, 0x2e, 0xc1 }); // ucomisd xmm0, xmm1
        try x86.enc.movImm32(&code, a, .r8, 0);
        try x86.enc.setccReg(&code, a, .a, .r8); // 1 iff xmm0 > xmm1 (0 on NaN!)
        try x86.enc.testReg64(&code, a, .r8, .r8);
        try x86.enc.jccRel32(&code, a, .ne, 0);
        const jne_end = code.items.len;
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.ret(&code, a);
        try image.patch(&code, jne_end, @intCast(code.items.len));
        try x86.enc.movImm32(&code, a, .rax, 1);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4d\x85\xc0"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (f64, f64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 1), run(2.0, 1.0));
            try testing.expectEqual(@as(u64, 0), run(1.0, 2.0));
            try testing.expectEqual(@as(u64, 0), run(1.0, 1.0));
            try testing.expectEqual(@as(u64, 0), run(math.nan(f64), 1.0));
            try testing.expectEqual(@as(u64, 0), run(1.0, math.nan(f64)));
        }
    }

    // 5. Negative controls: unzeroed upper bits before `setcc`, legacy high-byte `setb ah`, non-e/ne consumer (`jbe`),
    //    and intervening flag op.
    const preserve = [_]struct { input: []const u8, expected: []const u8 }{
        // Unzeroed `rax` before `setb al` -> upper 56 bits could be non-zero; MUST keep `test rax, rax`!
        .{
            .input = &.{ 0x48, 0x39, 0xf7, 0x0f, 0x92, 0xc0, 0x48, 0x85, 0xc0, 0x75, 0x01, 0xc3, 0xc3 },
            .expected = &.{ 0x48, 0x39, 0xf7, 0x0f, 0x92, 0xc0, 0x48, 0x85, 0xc0, 0x75, 0x01, 0xc3, 0xc3 },
        },
        // Legacy high-byte `setb ah` (`0f 92 c4`, no REX) MUST NOT match `setccFlagReusePass`!
        .{
            .input = &.{
                0x48, 0x39, 0xf7, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x0f,
                0x92, 0xc4, 0x48, 0x85, 0xc0, 0x75, 0x01, 0xc3, 0xc3,
            },
            .expected = &.{
                0x31, 0xc0, 0x48, 0x39, 0xf7, 0x0f, 0x92, 0xc4, 0x48,
                0x85, 0xc0, 0x75, 0x01, 0xc3, 0xc3,
            },
        },
        // Consumer `jbe` (0x76) is not `je`/`jne`; MUST keep `test r8, r8`!
        .{
            .input = &.{
                0x48, 0x39, 0xf7, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x41,
                0x0f, 0x92, 0xc0, 0x4d, 0x85, 0xc0, 0x76, 0x01, 0xc3, 0xc3,
            },
            .expected = &.{
                0x45, 0x31, 0xc0, 0x48, 0x39, 0xf7, 0x41, 0x0f, 0x92,
                0xc0, 0x4d, 0x85, 0xc0, 0x76, 0x01, 0xc3, 0xc3,
            },
        },
        // Intervening `add rdx, 1` clobbers flags between `setb` and `test`; MUST keep `test`!
        .{
            .input = &.{
                0x48, 0x39, 0xf7, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0f, 0x92,
                0xc0, 0x48, 0x83, 0xc2, 0x01, 0x4d, 0x85, 0xc0, 0x75, 0x01, 0xc3, 0xc3,
            },
            .expected = &.{
                0x45, 0x31, 0xc0, 0x48, 0x39, 0xf7, 0x41, 0x0f, 0x92, 0xc0, 0x48,
                0x83, 0xc2, 0x01, 0x4d, 0x85, 0xc0, 0x75, 0x01, 0xc3, 0xc3,
            },
        },
    };
    for (preserve) |case| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, case.input);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, case.expected, buf.items);
    }

    // 6. Negative liveness guards:
    //    (a) Unprefixed `bsf`/`bsr` preserves its destination when source == 0 on AMD64, so `mov eax, 0; setb al`
    //        MUST NOT be deleted before `bsf rax, rdx` / `bsr rax, rdx` (even though `test` is eliminated).
    //    (b) Taken-edge-only read of `r8` MUST keep `mov r8d, 0; setb r8b` (even though `test` is eliminated).
    for ([_]u8{ 0xbc, 0xbd }) |bitscan_op| {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.movImm32(&code, a, .rax, 42);
        try x86.enc.cmpReg32(&code, a, .rdi, .rsi);
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.setccReg(&code, a, .b, .rax);
        try x86.enc.testReg32(&code, a, .rax, .rax);
        try x86.enc.jccRel32(&code, a, .e, 0);
        const je_done = code.items.len;
        try x86.enc.xorReg32(&code, a, .rdx, .rdx);
        try code.appendSlice(a, &.{ 0x48, 0x0f, bitscan_op, 0xc2 }); // bsf/bsr rax, rdx
        try x86.enc.ret(&code, a);
        try image.patch(&code, je_done, @intCast(code.items.len));
        try x86.enc.xorReg32(&code, a, .rax, .rax);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        // `test eax, eax` is eliminated, but `setb al` (`0f 92 c0`) MUST remain live for `bsf`/`bsr`.
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x85\xc0"));
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x0f\x92\xc0"));
    }
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.cmpReg64(&code, a, .rdi, .rsi);
        try x86.enc.movImm32(&code, a, .r8, 0);
        try x86.enc.setccReg(&code, a, .b, .r8);
        try x86.enc.testReg64(&code, a, .r8, .r8);
        try x86.enc.jccRel32(&code, a, .ne, 0);
        const jne_taken = code.items.len;
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.ret(&code, a);
        try image.patch(&code, jne_taken, @intCast(code.items.len));
        try x86.enc.movReg64(&code, a, .rax, .r8); // taken-edge-only read of r8!
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4d\x85\xc0"));
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x41\x0f\x92\xc0"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 1), run(3, 5));
            try testing.expectEqual(@as(u64, 0), run(5, 3));
        }
    }
}

test "x86 peephole cross-branch and 32-bit/shift redundantTestPass guards width and sign flags" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive: `sub rdi, 1; jb underflow; test rdi, rdi; je zero` deletes `test rdi, rdi` across `jb`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rdi, 1);
        try x86.enc.jccRel32(&code, a, .b, 0);
        const jb_end = code.items.len;
        try x86.enc.testReg64(&code, a, .rdi, .rdi);
        try x86.enc.jccRel32(&code, a, .e, 0);
        const je_end = code.items.len;
        try x86.enc.movImm32(&code, a, .rax, 2);
        try x86.enc.ret(&code, a);
        try image.patch(&code, jb_end, @intCast(code.items.len));
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.ret(&code, a);
        try image.patch(&code, je_end, @intCast(code.items.len));
        try x86.enc.movImm32(&code, a, .rax, 1);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x85\xff"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 0), run(0));
            try testing.expectEqual(@as(u64, 1), run(1));
            try testing.expectEqual(@as(u64, 2), run(2));
        }
    }

    // 2. Positive: `test rdi, rdi; je; test rdi, rdi; jl` drops 2nd `test`, and 32-bit `and`/`shr`/`xor` -> 64-bit `test`.
    const elim_cases = [_]struct { input: []const u8, expected: []const u8 }{
        // test rdi, rdi; je +6; test rdi, rdi; jl +1; ret; ret
        .{
            .input = &.{ 0x48, 0x85, 0xff, 0x74, 0x06, 0x48, 0x85, 0xff, 0x7c, 0x01, 0xc3, 0xc3 },
            .expected = &.{ 0x48, 0x85, 0xff, 0x74, 0x03, 0x7c, 0x01, 0xc3, 0xc3 },
        },
        // and edi, 1; test rdi, rdi; jne +1; ret; ret (32-bit zero-extending write -> 64-bit ZF)
        .{
            .input = &.{ 0x83, 0xe7, 0x01, 0x48, 0x85, 0xff, 0x75, 0x01, 0xc3, 0xc3 },
            .expected = &.{ 0x83, 0xe7, 0x01, 0x75, 0x01, 0xc3, 0xc3 },
        },
        // shr edi, 4; test rdi, rdi; je +1; ret; ret
        .{
            .input = &.{ 0xc1, 0xef, 0x04, 0x48, 0x85, 0xff, 0x74, 0x01, 0xc3, 0xc3 },
            .expected = &.{ 0xc1, 0xef, 0x04, 0x74, 0x01, 0xc3, 0xc3 },
        },
        // xor eax, eax; test rax, rax; jl +1; ret; ret (32-bit self-xor zeroes all 64 bits -> all_logic)
        .{
            .input = &.{ 0x31, 0xc0, 0x48, 0x85, 0xc0, 0x7c, 0x01, 0xc3, 0xc3 },
            .expected = &.{ 0x31, 0xc0, 0x7c, 0x01, 0xc3, 0xc3 },
        },
        // neg rdi; test rdi, rdi; je +1; ret; ret
        .{
            .input = &.{ 0x48, 0xf7, 0xdf, 0x48, 0x85, 0xff, 0x74, 0x01, 0xc3, 0xc3 },
            .expected = &.{ 0x48, 0xf7, 0xdf, 0x74, 0x01, 0xc3, 0xc3 },
        },
    };
    for (elim_cases) |case| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, case.input);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, case.expected, buf.items);
    }

    // 3. Negative controls: 32-bit `test edi, edi` does NOT zero upper 32 bits; 64-bit `sub rdi, 1` does NOT match
    //    `test edi, edi`; 32-bit `shr edi, 32` is a 0-shift no-op; 32-bit `and edi, imm` does NOT match 64-bit `js`.
    const preserve = [_][]const u8{
        // test edi, edi; test rdi, rdi; je +1; ret; ret
        &.{ 0x85, 0xff, 0x48, 0x85, 0xff, 0x74, 0x01, 0xc3, 0xc3 },
        // sub rdi, 1; test edi, edi; je +1; ret; ret
        &.{ 0x48, 0x83, 0xef, 0x01, 0x85, 0xff, 0x74, 0x01, 0xc3, 0xc3 },
        // shr edi, 32; test rdi, rdi; je +1; ret; ret
        &.{ 0xc1, 0xef, 0x20, 0x48, 0x85, 0xff, 0x74, 0x01, 0xc3, 0xc3 },
        // and edi, -1; test rdi, rdi; js +1; ret; ret (bit 31 != bit 63)
        &.{ 0x83, 0xe7, 0xff, 0x48, 0x85, 0xff, 0x78, 0x01, 0xc3, 0xc3 },
    };
    for (preserve) |seq| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, seq);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, seq, buf.items);
    }
}

test "x86 peephole rewriteFlagConsumers crosses partial-flag ops and dead-flag joins soundly" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive: `cmp; mov 0; sete; test; je; mov; shl $32; or $1; ret` folds to `cmp; jne; ...`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.movReg64(&code, a, .rdx, .rdi);
        try x86.enc.cmpImm64(&code, a, .rdx, -1);
        try x86.enc.movImm32(&code, a, .rdi, 0);
        try x86.enc.setccReg(&code, a, .e, .rdi);
        try x86.enc.testReg64(&code, a, .rdi, .rdi);
        try x86.enc.jccRel32(&code, a, .e, 0);
        const je_end = code.items.len;
        try x86.enc.movReg64(&code, a, .rdi, .rsi);
        try x86.enc.shlImm64(&code, a, .rdi, 32);
        try x86.enc.orImm64(&code, a, .rdi, 1);
        try x86.enc.movReg64(&code, a, .rax, .rdi);
        try x86.enc.ret(&code, a);
        try image.patch(&code, je_end, @intCast(code.items.len));
        try x86.enc.movReg64(&code, a, .rdi, .rdx);
        try x86.enc.movReg64(&code, a, .rax, .rdi);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\xbf\x00\x00\x00\x00"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x0f\x94"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x85\xff"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, (0x1234 << 32) | 1), run(math.maxInt(u64), 0x1234));
            try testing.expectEqual(@as(u64, 0), run(0, 0x1234));
            try testing.expectEqual(@as(u64, 42), run(42, 0x1234));
        }
    }

    // 2. Positive: `imul` + `add` + `ret` after `je` folds `mov 0; setl; test; je` to `jge`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.cmpReg64(&code, a, .rdi, .rsi);
        try x86.enc.movImm32(&code, a, .r8, 0);
        try x86.enc.setccReg(&code, a, .l, .r8);
        try x86.enc.testReg64(&code, a, .r8, .r8);
        try x86.enc.jccRel32(&code, a, .e, 0);
        const je_end = code.items.len;
        try x86.enc.imulReg64(&code, a, .rdi, .rdx);
        try x86.enc.addImm64(&code, a, .rdi, 7);
        try x86.enc.movReg64(&code, a, .rax, .rdi);
        try x86.enc.ret(&code, a);
        try image.patch(&code, je_end, @intCast(code.items.len));
        try x86.enc.movReg64(&code, a, .rax, .rsi);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x0f\x9c"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4d\x85\xc0"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (i64, i64, i64) callconv(.{ .x86_64_sysv = .{} }) i64, 0);
            try testing.expectEqual(@as(i64, 3 * 5 + 7), run(3, 10, 5));
            try testing.expectEqual(@as(i64, 10), run(10, 10, 5));
            try testing.expectEqual(@as(i64, 10), run(12, 10, 5));
        }
    }

    // 3. Positive: join target with dead flags (`mov rdx, rax; ret`) allows `setccFlagReusePass` to fold.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.cmpReg64(&code, a, .rdi, .rsi);
        try x86.enc.movImm32(&code, a, .r8, 0);
        try x86.enc.setccReg(&code, a, .l, .r8);
        try x86.enc.testReg64(&code, a, .r8, .r8);
        try x86.enc.jccRel32(&code, a, .e, 0);
        const je_join = code.items.len;
        try x86.enc.movImm32(&code, a, .rax, 9);
        try image.patch(&code, je_join, @intCast(code.items.len));
        try x86.enc.movReg64(&code, a, .rdx, .rax);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x0f\x9c"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4d\x85\xc0"));
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (i64, i64) callconv(.{ .x86_64_sysv = .{} }) i64, 0);
            try testing.expectEqual(@as(i64, 9), run(-2, 5));
            try testing.expectEqual(@as(i64, 0), run(5, 5));
            try testing.expectEqual(@as(i64, 0), run(8, 5));
        }
    }

    // 4. Negative controls: partial-flag ops (`shl r, cl`, `shl r, 32`, `imul`) followed by flag readers
    //    (`jb`, `je`, `adc`), and a join point that reads flags (`cmove`), MUST NOT fold.
    const preserve = [_]struct { input: []const u8, expected: []const u8 }{
        // Variable shift `shl rdx, cl` preserves CF when cl == 0 -> `jb` reads old CF; MUST keep `test r8, r8`!
        .{
            .input = &.{
                0x48, 0x39, 0xf7, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0f, 0x94, 0xc0, 0x4d, 0x85, 0xc0,
                0x74, 0x06, 0x48, 0xd3, 0xe2, 0x72, 0x01, 0xc3, 0xc3,
            },
            .expected = &.{
                0x45, 0x31, 0xc0, 0x48, 0x39, 0xf7, 0x41, 0x0f, 0x94, 0xc0, 0x4d, 0x85, 0xc0,
                0x74, 0x06, 0x48, 0xd3, 0xe2, 0x72, 0x01, 0xc3, 0xc3,
            },
        },
        // Immediate shift `shl rdx, 32` followed by `jb` -> `flagsDead` false; MUST keep `test r8, r8`!
        .{
            .input = &.{
                0x48, 0x39, 0xf7, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0f, 0x94, 0xc0, 0x4d, 0x85, 0xc0,
                0x74, 0x07, 0x48, 0xc1, 0xe2, 0x20, 0x72, 0x01, 0xc3, 0xc3,
            },
            .expected = &.{
                0x45, 0x31, 0xc0, 0x48, 0x39, 0xf7, 0x41, 0x0f, 0x94, 0xc0, 0x4d, 0x85, 0xc0,
                0x74, 0x07, 0x48, 0xc1, 0xe2, 0x20, 0x72, 0x01, 0xc3, 0xc3,
            },
        },
        // `imul rax, rdx` followed by `je` -> `flagsDead` false; MUST keep `test r8, r8`!
        .{
            .input = &.{
                0x48, 0x39, 0xf7, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0f, 0x94, 0xc0, 0x4d, 0x85, 0xc0,
                0x74, 0x07, 0x48, 0x0f, 0xaf, 0xc2, 0x74, 0x01, 0xc3, 0xc3,
            },
            .expected = &.{
                0x45, 0x31, 0xc0, 0x48, 0x39, 0xf7, 0x41, 0x0f, 0x94, 0xc0, 0x4d, 0x85, 0xc0,
                0x74, 0x07, 0x48, 0x0f, 0xaf, 0xc2, 0x74, 0x01, 0xc3, 0xc3,
            },
        },
        // `shl rdx, 32` followed by `adc rax, rdx` -> `flagsDead` false; MUST keep `test r8, r8`!
        .{
            .input = &.{
                0x48, 0x39, 0xf7, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0f, 0x94, 0xc0, 0x4d, 0x85, 0xc0,
                0x74, 0x08, 0x48, 0xc1, 0xe2, 0x20, 0x48, 0x11, 0xd0, 0xc3, 0xc3,
            },
            .expected = &.{
                0x45, 0x31, 0xc0, 0x48, 0x39, 0xf7, 0x41, 0x0f, 0x94, 0xc0, 0x4d, 0x85, 0xc0,
                0x74, 0x08, 0x48, 0xc1, 0xe2, 0x20, 0x48, 0x11, 0xd0, 0xc3, 0xc3,
            },
        },
        // Join point reads flags (`cmove rax, rdx`) -> MUST NOT fold across join!
        .{
            .input = &.{
                0x48, 0x39, 0xf7, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0f, 0x94, 0xc0, 0x4d, 0x85, 0xc0,
                0x74, 0x03, 0x48, 0x89, 0xf0, 0x48, 0x0f, 0x44, 0xc2, 0xc3,
            },
            .expected = &.{
                0x45, 0x31, 0xc0, 0x48, 0x39, 0xf7, 0x41, 0x0f, 0x94, 0xc0, 0x4d, 0x85, 0xc0,
                0x74, 0x03, 0x48, 0x89, 0xf0, 0x48, 0x0f, 0x44, 0xc2, 0xc3,
            },
        },
    };
    for (preserve) |case| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, case.input);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, case.expected, buf.items);
    }
}

test "x86 peephole deadMovePass forwards zero-extending 32-bit and 64-bit moves into test" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive: `mov edi, edx; test rdi, rdi; jne Lerr` -> `test edx, edx; jne Lerr` when `rdi` dies.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.movReg32(&code, a, .rdi, .rdx);
        try x86.enc.testReg64(&code, a, .rdi, .rdi);
        try x86.enc.jccRel32(&code, a, .ne, 0);
        const jne_err = code.items.len;
        try x86.enc.movReg64(&code, a, .rdi, .rsi);
        try x86.enc.addImm64(&code, a, .rdi, 1);
        try x86.enc.movReg64(&code, a, .rax, .rdi);
        try x86.enc.ret(&code, a);
        try image.patch(&code, jne_err, @intCast(code.items.len));
        try x86.enc.movReg64(&code, a, .rdi, .rdx);
        try x86.enc.shrImm64(&code, a, .rdi, 32);
        try x86.enc.movReg64(&code, a, .rax, .rdi);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, &.{ 0x85, 0xd2 }, code.items[0..2]); // mov edi, edx folded into test edx, edx
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x85\xff"));
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x85\xd2")); // test edx, edx
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 100), run(0, 99, 0));
            try testing.expectEqual(@as(u64, 100), run(0, 99, 0x0000_0005_0000_0000)); // high32 != 0, low32 == 0
            try testing.expectEqual(@as(u64, 7), run(0, 99, 0x0000_0007_8000_0000)); // bit 31 == 1
            try testing.expectEqual(@as(u64, 9), run(0, 99, 0x0000_0009_0000_0001));
        }
    }

    // 2. Positive: high registers (`mov r9d, r12d; test r9, r9; je`), self-move (`mov edi, edi; test rdi, rdi; je`),
    //    and chained `mov r8, rax; mov r9d, r8d; test r9, r9; jne` cascading all the way to `test eax, eax; jne`.
    const fold_cases = [_]struct { input: []const u8, expected: []const u8 }{
        // mov r9d, r12d (45 89 e1); test r9, r9 (4d 85 c9); je +1; ret; ret -> test r12d, r12d (45 85 e4); je +1; ret;
        // ret
        .{
            .input = &.{ 0x45, 0x89, 0xe1, 0x4d, 0x85, 0xc9, 0x74, 0x01, 0xc3, 0xc3 },
            .expected = &.{ 0x45, 0x85, 0xe4, 0x74, 0x01, 0xc3, 0xc3 },
        },
        // mov r8d, r8d (45 89 c0); test r8, r8 (4d 85 c0); je +1; ret; ret -> test r8d, r8d (45 85 c0); je +1; ret; ret
        .{
            .input = &.{ 0x45, 0x89, 0xc0, 0x4d, 0x85, 0xc0, 0x74, 0x01, 0xc3, 0xc3 },
            .expected = &.{ 0x45, 0x85, 0xc0, 0x74, 0x01, 0xc3, 0xc3 },
        },
        // mov edi, edi (89 ff); test rdi, rdi (48 85 ff); je +4; mov rdi, rsi; ret; mov rdi, rdx; ret
        .{
            .input = &.{ 0x89, 0xff, 0x48, 0x85, 0xff, 0x74, 0x04, 0x48, 0x89, 0xf7, 0xc3, 0x48, 0x89, 0xd7, 0xc3 },
            .expected = &.{ 0x85, 0xff, 0x74, 0x04, 0x48, 0x89, 0xf7, 0xc3, 0x48, 0x89, 0xd7, 0xc3 },
        },
        // Cascade: mov r8, rax; mov r9d, r8d; test r9, r9; jne +1; ret; ret -> test eax, eax; jne +1; ret; ret
        .{
            .input = &.{ 0x49, 0x89, 0xc0, 0x45, 0x89, 0xc1, 0x4d, 0x85, 0xc9, 0x75, 0x01, 0xc3, 0xc3 },
            .expected = &.{ 0x85, 0xc0, 0x75, 0x01, 0xc3, 0xc3 },
        },
        // Partial cascade (rdx live, r9 dead): mov rdx, rax; mov r9d, edx; test r9, r9; jne +1; ret; ret
        .{
            .input = &.{ 0x48, 0x89, 0xc2, 0x41, 0x89, 0xd1, 0x4d, 0x85, 0xc9, 0x75, 0x01, 0xc3, 0xc3 },
            .expected = &.{ 0x48, 0x89, 0xc2, 0x85, 0xd2, 0x75, 0x01, 0xc3, 0xc3 },
        },
    };
    for (fold_cases) |case| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, case.input);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, case.expected, buf.items);
    }

    // 3. Negative controls: non-ZF flag consumers (`js`, `jns`, `jl`, `jp`), live `dst` on fallthrough or taken edge,
    //    live self-zero-extension, and `incoming != 0` on `test` MUST NOT fold.
    const preserve = [_][]const u8{
        // `js` reads SF (0 after 32->64 zext, bit31 after `test r32, r32`) -> MUST NOT fold!
        &.{ 0x41, 0x89, 0xd1, 0x4d, 0x85, 0xc9, 0x78, 0x01, 0xc3, 0xc3 },
        // `jns` reads SF -> MUST NOT fold!
        &.{ 0x41, 0x89, 0xd1, 0x4d, 0x85, 0xc9, 0x79, 0x01, 0xc3, 0xc3 },
        // `jl` reads SF != OF -> MUST NOT fold!
        &.{ 0x41, 0x89, 0xd1, 0x4d, 0x85, 0xc9, 0x7c, 0x01, 0xc3, 0xc3 },
        // `jp` reads PF (rejected by `.zf_only`) -> MUST NOT fold!
        &.{ 0x41, 0x89, 0xd1, 0x4d, 0x85, 0xc9, 0x7a, 0x01, 0xc3, 0xc3 },
        // Live `r9` on fallthrough (`mov rax, r9`) -> MUST NOT fold!
        &.{ 0x41, 0x89, 0xd1, 0x4d, 0x85, 0xc9, 0x75, 0x04, 0x4c, 0x89, 0xc8, 0xc3, 0xc3 },
        // Live `r9` on taken edge (`mov rax, r9`) -> MUST NOT fold!
        &.{ 0x41, 0x89, 0xd1, 0x4d, 0x85, 0xc9, 0x75, 0x01, 0xc3, 0x4c, 0x89, 0xc8, 0xc3 },
        // Live self-zero-extending `mov r8d, r8d` (`mov rax, r8`) -> MUST NOT fold!
        &.{ 0x45, 0x89, 0xc0, 0x4d, 0x85, 0xc0, 0x74, 0x04, 0x4c, 0x89, 0xc0, 0xc3, 0xc3 },
        // External jump targeting `test r9, r9` directly (`incoming[test] != 0`) -> MUST NOT fold!
        &.{ 0x48, 0x85, 0xf6, 0x74, 0x03, 0x41, 0x89, 0xd1, 0x4d, 0x85, 0xc9, 0x75, 0x01, 0xc3, 0xc3 },
    };
    for (preserve) |seq| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, seq);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, seq, buf.items);
    }

    // 4. ABI sensitivity: on SysV (`win = false`), `rdi`/`rsi` are volatile non-return GPRs so
    //    `mov edi, edx; test rdi, rdi; jne +1; ret; ret` folds to `test edx, edx; jne +1; ret; ret`.
    //    On Win64 (`win = true`), `rdi`/`rsi` are callee-saved and MUST NOT be dropped before `ret`.
    const sysv_only = [_]struct { input: []const u8, expected_sysv: []const u8 }{
        // mov edi, edx (89 d7); test rdi, rdi (48 85 ff); jne +1; ret; ret -> test edx, edx (85 d2); jne +1; ret; ret
        .{
            .input = &.{ 0x89, 0xd7, 0x48, 0x85, 0xff, 0x75, 0x01, 0xc3, 0xc3 },
            .expected_sysv = &.{ 0x85, 0xd2, 0x75, 0x01, 0xc3, 0xc3 },
        },
        // mov esi, edx (89 d6); test rsi, rsi (48 85 f6); je +1; ret; ret -> test edx, edx (85 d2); je +1; ret; ret
        .{
            .input = &.{ 0x89, 0xd6, 0x48, 0x85, 0xf6, 0x74, 0x01, 0xc3, 0xc3 },
            .expected_sysv = &.{ 0x85, 0xd2, 0x74, 0x01, 0xc3, 0xc3 },
        },
    };
    for (sysv_only) |case| {
        var sysv_buf: ArrayListUnmanaged(u8) = .empty;
        defer sysv_buf.deinit(a);
        try sysv_buf.appendSlice(a, case.input);
        try optimize(arena.allocator(), a, &sysv_buf, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, case.expected_sysv, sysv_buf.items);

        var win_buf: ArrayListUnmanaged(u8) = .empty;
        defer win_buf.deinit(a);
        try win_buf.appendSlice(a, case.input);
        try optimize(arena.allocator(), a, &win_buf, .{}, .strict, .{ .win = true });
        try testing.expectEqualSlices(u8, case.input, win_buf.items);
    }

    // Negative control on SysV too: `mov edi, edx; test rdi, rdi; js +1; ret; ret` reads SF and must NOT narrow.
    {
        const js_seq = [_]u8{ 0x89, 0xd7, 0x48, 0x85, 0xff, 0x78, 0x01, 0xc3, 0xc3 };
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, &js_seq);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &js_seq, buf.items);
    }
}

test "x86 peephole folds lea, spill-load alu/cmp, load/2-addr retargets, self-zext32, and single-pred rsp forwarding" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. `mov + add/sub` -> 3-op `lea` (64-bit reg+reg, 64-bit -imm, 64-bit +imm) with JIT check.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.movReg64(&code, a, .rdx, .rdi);
        try x86.enc.addReg64(&code, a, .rdx, .rsi); // -> lea rdx, [rdi + rsi]
        try x86.enc.movReg64(&code, a, .r8, .rdx);
        try x86.enc.subImm64(&code, a, .r8, 7); // -> lea r8, [rdx - 7]
        try x86.enc.movReg64(&code, a, .rax, .r8);
        try x86.enc.addImm64(&code, a, .rax, 200); // -> lea rax, [r8 + 200]
        try x86.enc.addReg64(&code, a, .rax, .r8); // keep r8 live so deadMovePass does not collapse it
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x89"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x49\x89"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4c\x89"));
        try testing.expect(mem.countScalar(u8, code.items, 0x8d) >= 3);
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            const sum = 10 + 25;
            const r8v = sum - 7;
            try testing.expectEqual(@as(u64, (r8v + 200) + r8v), run(10, 25));
        }
    }

    // 2. `mov tmp, [rsp+disp]; alu/cmp dst, tmp` -> `alu/cmp dst, [rsp+disp]` when `tmp` dies (JIT verified).
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 0x18);
        try x86.enc.storeRsp64(&code, a, .rsi, 0x08);
        try x86.enc.storeRsp64(&code, a, .rdx, 0x10);
        try x86.enc.movReg64(&code, a, .rsi, .rdi); // clobber rsi/rdx so rspStoreForwardPass cannot forward
        try x86.enc.movReg64(&code, a, .rdx, .rdi);
        try x86.enc.loadRsp64(&code, a, .r8, 0x08);
        try x86.enc.addReg64(&code, a, .rsi, .r8); // -> add rsi, [rsp+8]
        try x86.enc.loadRsp64(&code, a, .r9, 0x10);
        try x86.enc.cmpReg64(&code, a, .rsi, .r9); // -> cmp rsi, [rsp+16]
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.setccReg(&code, a, .a, .rax);
        try x86.enc.addReg64(&code, a, .rax, .rsi);
        try x86.enc.addImm64(&code, a, .rsp, 0x18);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        // Both dead-temp `[rsp+disp]` loads (`4c 8b 44 24 08` / `4c 8b 4c 24 10`) folded into `add`/`cmp` memory ops.
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4c\x8b\x44\x24\x08"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4c\x8b\x4c\x24\x10"));
        try testing.expect(mem.find(u8, code.items, "\x48\x03\x74\x24\x08") != null); // add rsi, [rsp+8]
        try testing.expect(mem.find(u8, code.items, "\x48\x3b\x74\x24\x10") != null); // cmp rsi, [rsp+16]
        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0x18);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64, u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 15 + 1), run(10, 5, 10));
            try testing.expectEqual(@as(u64, 5), run(0, 5, 10));
        }
    }

    // 3. `[rsp+disp]` load retargeting (`mov r8, [rsp+8]; mov rax, r8` -> `mov rax, [rsp+8]`) and
    //    2-address chain retargeting (`mov r8, rdi; xor r8, rsi; mov rax, r8` -> `mov rax, rdi; xor rax, rsi`).
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.movReg64(&code, a, .r8, .rdi);
        try x86.enc.xorReg64(&code, a, .r8, .rsi);
        try x86.enc.movReg64(&code, a, .rax, .r8);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        // `mov r8, rdi; xor r8, rsi; mov rax, r8; ret` -> `mov rax, rdi; xor rax, rsi; ret`.
        try testing.expectEqualSlices(u8, &.{ 0x48, 0x89, 0xf8, 0x48, 0x31, 0xf0, 0xc3 }, code.items);

        var ld_code: ArrayListUnmanaged(u8) = .empty;
        defer ld_code.deinit(a);
        try x86.enc.loadRsp64(&ld_code, a, .r8, 0x08);
        try x86.enc.movReg64(&ld_code, a, .rax, .r8);
        try x86.enc.ret(&ld_code, a);
        try optimize(arena.allocator(), a, &ld_code, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, &.{ 0x48, 0x8b, 0x44, 0x24, 0x08, 0xc3 }, ld_code.items);
    }

    // 4. Redundant `mov r32, r32` eliminated after `movzx`/`add r32`, preserved after 64-bit write or `movsxd`.
    {
        var elim: ArrayListUnmanaged(u8) = .empty;
        defer elim.deinit(a);
        try elim.appendSlice(a, &.{ 0x40, 0x0f, 0xb6, 0xc7 }); // movzx eax, dil
        try x86.enc.movReg32(&elim, a, .rax, .rax); // redundant self-zext32
        try x86.enc.ret(&elim, a);
        try optimize(arena.allocator(), a, &elim, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, &.{ 0x40, 0x0f, 0xb6, 0xc7, 0xc3 }, elim.items);

        var keep_64: ArrayListUnmanaged(u8) = .empty;
        defer keep_64.deinit(a);
        try keep_64.appendSlice(a, &.{ 0x40, 0x0f, 0xb6, 0xc7 }); // movzx eax, dil
        try x86.enc.addImm64(&keep_64, a, .rax, -1); // 64-bit op may set upper 32 bits!
        try x86.enc.movReg32(&keep_64, a, .rax, .rax); // MUST stay!
        try x86.enc.ret(&keep_64, a);
        const before = try a.dupe(u8, keep_64.items);
        defer a.free(before);
        try optimize(arena.allocator(), a, &keep_64, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, before, keep_64.items);
    }

    // 5. Negative controls: live flags block `mov+add` -> `lea`, live temp blocks spill-load fold,
    //    `op` reading final dst blocks 2-address retargeting, and 2-pred merge blocks `rsp` forwarding.
    const preserve = [_][]const u8{
        // Live CF (`jc`) after `add rax, rsi` MUST prevent `lea` fold.
        &.{ 0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0x72, 0x01, 0xc3, 0xc3 },
        // `sub rax, minInt(i32)` (`81 e8 00 00 00 80`) cannot negate displacement in `lea`.
        &.{ 0x48, 0x89, 0xf8, 0x48, 0x81, 0xe8, 0x00, 0x00, 0x00, 0x80, 0xc3 },
        // Live temp `r8` (`mov rdx, r8`) MUST prevent folding `mov r8, [rsp+8]; add rax, r8`.
        &.{ 0x4c, 0x8b, 0x44, 0x24, 0x08, 0x4c, 0x01, 0xc0, 0x4c, 0x89, 0xc2, 0xc3 },
        // `xor r8, rax` reads final dst `rax`, so `mov r8, rdi; xor r8, rax; mov rax, r8` MUST NOT retarget.
        &.{ 0x49, 0x89, 0xf8, 0x49, 0x31, 0xc0, 0x4c, 0x89, 0xc0, 0xc3 },
    };
    for (preserve) |seq| {
        var buf: ArrayListUnmanaged(u8) = .empty;
        defer buf.deinit(a);
        try buf.appendSlice(a, seq);
        try optimize(arena.allocator(), a, &buf, .{}, .strict, .{});
        try testing.expectEqualSlices(u8, seq, buf.items);
    }

    // 2-predecessor merge block MUST NOT receive forwarded `[rsp+8]` value from only one edge.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 0x18);
        try x86.enc.storeRsp64(&code, a, .rsi, 0x08);
        try x86.enc.testReg64(&code, a, .rdi, .rdi);
        try x86.enc.jccRel32(&code, a, .e, 0);
        const je_merge = code.items.len;
        try x86.enc.storeRsp64(&code, a, .rdx, 0x08); // second pred stores different value!
        try image.patch(&code, je_merge, @intCast(code.items.len));
        try x86.enc.loadRsp64(&code, a, .rax, 0x08); // merge: MUST keep `[rsp+8]` load!
        try x86.enc.addImm64(&code, a, .rsp, 0x18);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{});
        try testing.expectEqual(@as(usize, 1), mem.count(u8, code.items, "\x48\x8b\x44\x24\x08"));
    }
}

test "x86 peephole deadSpillStorePass removes forwarded loop spill stores while preserving live and unsafe slots" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive: loop computes into `r8`, spills to `[rsp+0x10]` (within `[0x10, 0x20)`), `rspStoreForwardPass`
    //    forwards its only load to `add rax, r8`, leaving `[rsp+0x10]` unread everywhere -> dead store deleted,
    //    while `lea rcx, [rsp+0]` + `mov [rsp+0], rdi` (a stack_obj below `spill_start`) stays untouched.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 0x28);
        try x86.enc.leaBase64(&code, a, .rcx, .rsp, 0); // stack_obj below spill_start (0x10)
        try x86.enc.storeRsp64(&code, a, .rdi, 0); // stack_obj store: MUST survive
        try x86.enc.xorReg32(&code, a, .rax, .rax);
        const loop_off: u32 = @intCast(code.items.len);
        try x86.enc.movReg64(&code, a, .r8, .rsi);
        try x86.enc.addImm64(&code, a, .r8, 3);
        try x86.enc.storeRsp64(&code, a, .r8, 0x10); // forwarded below -> dead everywhere!
        try x86.enc.storeImmBase64(&code, a, .rsp, 0x18, 99); // unread imm spill -> dead everywhere!
        try x86.enc.loadRsp64(&code, a, .r9, 0x10);
        try x86.enc.addReg64(&code, a, .rax, .r9);
        try x86.enc.subImm64(&code, a, .rsi, 1);
        try x86.enc.jccRel32(&code, a, .ne, @as(i32, @intCast(loop_off)) - @as(i32, @intCast(code.items.len + 6)));
        try x86.enc.addReg64(&code, a, .rax, .rcx);
        try x86.enc.subReg64(&code, a, .rax, .rcx); // keep rcx live, return sum
        try x86.enc.addImm64(&code, a, .rsp, 0x28);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{
            .spill_start = 0x10,
            .spill_end = 0x20,
        });
        // Both dead spill stores (`[rsp+0x10]` and `[rsp+0x18]`) must be gone; stack_obj store at `[rsp+0]` kept.
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4c\x89\x44\x24\x10"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\xc7\x44\x24\x18"));
        try testing.expect(mem.find(u8, code.items, "\x48\x89\x3c\x24") != null);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0x28);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const f = try loaded.getFn(*const fn (u64, u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            // rsi = 4 -> (4+3)+(3+3)+(2+3)+(1+3) = 7+6+5+4 = 22
            try testing.expectEqual(@as(u64, 22), f(123, 4));
        }
    }

    // 1a. Positive: non-escaping one-past-the-end `lea rax, [rsp + spill_start]; cmp rcx, rax; mov eax, 0`
    //     from an abutting `stack_alloc` does not block deleting unread spill stores in `[spill_start, spill_end)`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 0x18);
        try x86.enc.leaBase64(&code, a, .rax, .rsp, 0x08);
        try x86.enc.leaBase64(&code, a, .rcx, .rsp, 0);
        try x86.enc.cmpReg64(&code, a, .rax, .rcx);
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.storeRsp64(&code, a, .rdi, 0x08);
        try x86.enc.loadRsp64(&code, a, .rax, 0x08);
        try x86.enc.addImm64(&code, a, .rsp, 0x18);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{
            .spill_start = 0x08,
            .spill_end = 0x10,
        });
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x89\x7c\x24\x08"));
    }

    // 1b. Positive: direct relocated tail call (`jmp rel32` with `.call` relocation) after `add rsp` epilogue.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 0x18);
        try x86.enc.storeRsp64(&code, a, .rdi, 0x08);
        try x86.enc.loadRsp64(&code, a, .rax, 0x08);
        try x86.enc.addImm64(&code, a, .rsp, 0x18);
        const tail_jmp_pos: u32 = @intCast(code.items.len);
        try x86.enc.jmpRel32(&code, a, 0);
        var refs = [_]image.Relocation{.{ .call = .{ .word_idx = tail_jmp_pos + 1, .callee = 0 } }};
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{
            .refs = &refs,
            .spill_start = 0x08,
            .spill_end = 0x10,
        });
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x89\x7c\x24\x08"));
    }

    // 2. Negative: spill slot read across a loop back-edge MUST be kept.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 0x18);
        try x86.enc.storeRsp64(&code, a, .rdi, 0x08);
        const loop_off: u32 = @intCast(code.items.len);
        try x86.enc.loadRsp64(&code, a, .rax, 0x08);
        try x86.enc.addImm64(&code, a, .rax, 1);
        try x86.enc.storeRsp64(&code, a, .rax, 0x08);
        try x86.enc.subImm64(&code, a, .rsi, 1);
        try x86.enc.jccRel32(&code, a, .ne, @as(i32, @intCast(loop_off)) - @as(i32, @intCast(code.items.len + 6)));
        try x86.enc.addImm64(&code, a, .rsp, 0x18);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{
            .spill_start = 0x08,
            .spill_end = 0x10,
        });
        try testing.expect(mem.find(u8, code.items, "\x48\x89\x44\x24\x08") != null);
        try testing.expect(mem.find(u8, code.items, "\x48\x8b\x44\x24\x08") != null);
    }

    // 3. Negative: `lea` into `[spill_start, spill_end)` or mid-body `push`/`pop` must bail out cleanly.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 0x18);
        try x86.enc.storeRsp64(&code, a, .rdi, 0x08);
        try x86.enc.leaBase64(&code, a, .rax, .rsp, 0x08);
        try x86.enc.movReg64(&code, a, .rcx, .rax);
        try x86.enc.loadBase64(&code, a, .rax, .rcx, 0);
        try x86.enc.addImm64(&code, a, .rsp, 0x18);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{
            .spill_start = 0x08,
            .spill_end = 0x10,
        });
        try testing.expect(mem.find(u8, code.items, "\x48\x89\x7c\x24\x08") != null);
    }
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 0x18);
        try x86.enc.storeRsp64(&code, a, .rdi, 0x08);
        try x86.enc.pushReg(&code, a, .rsi); // shifts RSP by -8 mid-body!
        try x86.enc.loadRsp64(&code, a, .rax, 0x10); // reads the `[rsp+0x08]` stored before push!
        try x86.enc.popReg(&code, a, .rsi);
        try x86.enc.addImm64(&code, a, .rsp, 0x18);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{
            .spill_start = 0x08,
            .spill_end = 0x18,
        });
        try testing.expect(mem.find(u8, code.items, "\x48\x89\x7c\x24\x08") != null);
    }
    // 4. Negative: standalone `pop` reading `[rsp]` without prior `add rsp, >= spill_end` and `[rbp - 8]` aliasing
    //    `[rsp + 8]` after `mov rbp, rsp; sub rsp, 16` MUST both bail out and preserve the store.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.subImm64(&code, a, .rsp, 8);
        try x86.enc.storeRsp64(&code, a, .rdi, 0);
        try x86.enc.popReg(&code, a, .rax);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{
            .spill_start = 0,
            .spill_end = 8,
        });
        try testing.expect(mem.find(u8, code.items, "\x48\x89\x3c\x24") != null);
    }
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.pushReg(&code, a, .rbp);
        try x86.enc.movReg64(&code, a, .rbp, .rsp);
        try x86.enc.subImm64(&code, a, .rsp, 0x10);
        try x86.enc.storeRsp64(&code, a, .rdi, 0x08);
        try x86.enc.loadBase64(&code, a, .rax, .rbp, -8); // aliases [rsp + 8]!
        try x86.enc.addImm64(&code, a, .rsp, 0x10);
        try x86.enc.popReg(&code, a, .rbp);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{
            .spill_start = 0x08,
            .spill_end = 0x10,
        });
        try testing.expect(mem.find(u8, code.items, "\x48\x89\x7c\x24\x08") != null);
    }
}

test "x86 peephole folds dead add/sub/lea address producers into indexed GPR loads and stores" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive: `add rsi, rdi; mov r8d, [rsi]` -> `mov r8d, [rsi + rdi*1]`, `lea r9, [rdi + rdx*4 + 4];
    //    mov [r9 + 4], ecx` -> `mov [rdi + rdx*4 + 8], ecx`, and `sub rdi, 8; mov eax, [rdi + 20]` ->
    //    `mov eax, [rdi + 12]` with live JIT execution under SysV (`win = false`).
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        // fn(buf: [*]u32 (rdi), byte_off: u64 (rsi), idx: u64 (rdx), val: u32 (rcx)) -> u64
        // a) `add rsi, rdi; mov r8d, [rsi]` (rsi dies, flags dead)
        try x86.enc.addReg64(&code, a, .rsi, .rdi);
        try x86.enc.loadBase32(&code, a, .r8, .rsi, 0);
        // b) `lea r9, [rdi + rdx*4 + 4]; mov [r9 + 4], ecx` (r9 dies)
        try x86.enc.leaIndexed64(&code, a, .r9, .rdi, .rdx, .x4, 4);
        try x86.enc.storeBase32(&code, a, .rcx, .r9, 4);
        // c) `sub rdi, 8; mov eax, [rdi + 20]` (rdi dies, flags dead)
        try x86.enc.subImm64(&code, a, .rdi, 8);
        try x86.enc.loadBase32(&code, a, .rax, .rdi, 20);
        try x86.enc.addReg64(&code, a, .rax, .r8);
        try x86.enc.ret(&code, a);

        const before_len = code.items.len;
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(code.items.len < before_len);
        // `add rsi, rdi` (`48 01 fe`), `lea r9, ...` (`4c 8d 4c 97 04`), and `sub rdi, 8` (`48 83 ef 08`) all folded!
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x01\xfe"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4c\x8d\x4c\x97\x04"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x83\xef\x08"));

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const f = try loaded.getFn(*const fn ([*]u32, u64, u64, u32) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            var arr = [_]u32{ 10, 20, 30, 40 };
            // byte_off=4 -> arr[1]=20; idx=1 -> store 77 at byte 12 (arr[3]); load byte 12 (arr[3]=77) -> 20+77=97
            try testing.expectEqual(@as(u64, 97), f(&arr, 4, 1, 77));
            try testing.expectEqual(@as(u32, 77), arr[3]);
        }
    }

    // 1b. Positive: `dst == addr.dst` overwrite, `rsp`/`r13` bases, signed 8-bit load, narrow 8-bit store of `sil`
    //     (requiring REX `0x40`), and `sub rdi, minInt(i32)` with compensating negative displacement.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.leaIndexed64(&code, a, .rax, .r13, .rdx, .x2, 0);
        try x86.enc.loadSextBase8(&code, a, .rax, .rax, 0); // dst == addr.dst, r13 base disp0
        try x86.enc.leaBase64(&code, a, .r9, .rsp, 8);
        try x86.enc.storeBase8(&code, a, .rsi, .r9, 0); // rsp base + sil REX store
        try x86.enc.subImm64(&code, a, .rdi, math.minInt(i32));
        try x86.enc.loadBase64(&code, a, .rdx, .rdi, -8); // +2147483648 - 8 = 2147483640 fits i32
        try x86.enc.addReg64(&code, a, .rax, .rdx);
        try x86.enc.ret(&code, a);
        const before_len = code.items.len;
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(code.items.len < before_len);
        // None of the three address producers (`lea rax`, `lea r9`, `sub rdi, minInt`) remain.
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x49\x8d\x44\x55\x00"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x4c\x8d\x4c\x24\x08"));
        try testing.expectEqual(@as(usize, 0), mem.count(u8, code.items, "\x48\x81\xef\x00\x00\x00\x80"));
    }

    // 2. Negative: live address register, live flags after `add`, store writing address register itself,
    //    partial 8-bit `mov al, [base]` (`0x8a`), or i32 displacement overflow must NOT fold.
    {
        // Live `rsi` returned in `rax` after `add rsi, rdi; mov r8d, [rsi]; mov rax, rsi; ret`.
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.addReg64(&code, a, .rsi, .rdi);
        try x86.enc.loadBase32(&code, a, .r8, .rsi, 0);
        try x86.enc.movReg64(&code, a, .rax, .rsi);
        try x86.enc.addReg64(&code, a, .rax, .r8);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\x48\x01\xfe") != null);
    }
    {
        // Live flags (`cmove`) after `add rsi, rdi; mov eax, [rsi]`.
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.addReg64(&code, a, .rsi, .rdi);
        try x86.enc.loadBase32(&code, a, .rax, .rsi, 0);
        try x86.enc.cmovReg64(&code, a, .e, .rax, .rdx);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\x48\x01\xfe") != null);
    }
    {
        // Store writes `rsi` itself (`add rsi, rdi; mov [rsi], rsi; ret`) -> must NOT fold!
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.addReg64(&code, a, .rsi, .rdi);
        try x86.enc.storeBase64(&code, a, .rsi, .rsi, 0);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\x48\x01\xfe") != null);
    }
    {
        // Partial 8-bit load `mov al, [rsi]` (`0x8a`) preserves upper bytes and must NOT fold into zero-extending `movzx`.
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.addReg64(&code, a, .rsi, .rdi);
        try x86.enc.loadBase8(&code, a, .rax, .rsi, 0);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\x48\x01\xfe") != null);
    }
    {
        // i32 displacement overflow (`lea r9, [rdi + 0x70000000]; mov eax, [r9 + 0x20000000]`) -> must NOT fold!
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.leaBase64(&code, a, .r9, .rdi, 0x7000_0000);
        try x86.enc.loadBase32(&code, a, .rax, .r9, 0x2000_0000);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\x4c\x8d\x8f") != null);
    }
}

test "x86 peephole folds general memory loads into alu/cmp across branches" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive: `mov r9, [rdi+0x10]; cmp rsi, r9; jb .trap` folds into `cmp rsi, [rdi+0x10]; jb .trap`
    //    because `gprDeadCfg` proves `r9` is dead on both arms (`ret` and `ud2`).
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase64(&code, a, .r9, .rdi, 0x10);
        try x86.enc.cmpReg64(&code, a, .rsi, .r9);
        const jcc_pos = code.items.len;
        try x86.enc.jccRel32(&code, a, .b, 0);
        try x86.enc.movReg64(&code, a, .rax, .rsi);
        try x86.enc.ret(&code, a);
        const trap_pos = code.items.len;
        try code.appendSlice(a, "\x0f\x0b");
        mem.writeInt(i32, code.items[jcc_pos + 2 ..][0..4], @intCast(trap_pos - (jcc_pos + 6)), .little);

        const before_len = code.items.len;
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(code.items.len < before_len);
        // `mov r9, [rdi+0x10]` (`4c 8b 4f 10`) becomes `cmp rsi, [rdi+0x10]` (`48 3b 77 10`).
        try testing.expect(mem.find(u8, code.items, "\x4c\x8b\x4f\x10") == null);
        try testing.expect(mem.find(u8, code.items, "\x48\x3b\x77\x10") != null);
    }

    // 2. Positive: `mov r8, [rdi+rsi*4+8]; cmp r8, rdx; jae .ok` folds into `cmp [rdi+rsi*4+8], rdx` (`0x39`),
    //    and 32-bit `mov eax, [rdi+4]; add r9d, eax` adds REX.R cleanly (`44 03 4f 04`),
    //    and 64-bit `[rsp+0x10]` narrows to 32-bit `add r14d, dword ptr [rsp+0x10]` (`44 03 74 24 10`).
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadIndexed64(&code, a, .r8, .rdi, .rsi, .x4, 8);
        try x86.enc.cmpReg64(&code, a, .r8, .rdx);
        const jcc_pos = code.items.len;
        try x86.enc.jccRel32(&code, a, .ae, 0);
        try code.appendSlice(a, "\x0f\x0b");
        const ok_pos = code.items.len;
        mem.writeInt(i32, code.items[jcc_pos + 2 ..][0..4], @intCast(ok_pos - (jcc_pos + 6)), .little);
        try x86.enc.loadBase32(&code, a, .rax, .rdi, 4);
        try x86.enc.addReg32(&code, a, .r9, .rax);
        try x86.enc.loadBase64(&code, a, .r8, .rsp, 0x10);
        try x86.enc.addReg32(&code, a, .r9, .r8);
        try x86.enc.movReg64(&code, a, .rax, .r9);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        // `cmp [rdi+rsi*4+8], rdx` (`48 39 54 b7 08`)
        try testing.expect(mem.find(u8, code.items, "\x48\x39\x54\xb7\x08") != null);
        // `add r9d, dword ptr [rdi+4]` (`44 03 4f 04`)
        try testing.expect(mem.find(u8, code.items, "\x44\x03\x4f\x04") != null);
        // `add r9d, dword ptr [rsp+0x10]` (`44 03 4c 24 10`)
        try testing.expect(mem.find(u8, code.items, "\x44\x03\x4c\x24\x10") != null);
    }

    // 2b. Positive: redundant REX stripping (`4c 8b 44 24 10; 44 01 c0` -> `03 44 24 10`),
    //     address-register aliases (`mov r8, [r8+0x10]; add rax, r8` and `mov r9, [rax+0x10]; add rax, r9`),
    //     and step 2 dead-address fold across a conditional branch.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase64(&code, a, .r8, .r8, 0x10);
        try x86.enc.addReg64(&code, a, .rax, .r8);
        try x86.enc.loadBase64(&code, a, .r8, .rsp, 0x10);
        try x86.enc.addReg32(&code, a, .rax, .r8);
        try x86.enc.loadBase64(&code, a, .r9, .rax, 0x10);
        try x86.enc.addReg64(&code, a, .rax, .r9);
        try x86.enc.addReg64(&code, a, .rsi, .rdi);
        try x86.enc.loadBase32(&code, a, .rdx, .rsi, 0);
        try x86.enc.cmpReg64(&code, a, .rdx, .rax);
        const jcc_pos = code.items.len;
        try x86.enc.jccRel32(&code, a, .e, 0);
        try x86.enc.ret(&code, a);
        const eq_pos = code.items.len;
        mem.writeInt(i32, code.items[jcc_pos + 2 ..][0..4], @intCast(eq_pos - (jcc_pos + 6)), .little);
        try x86.enc.movReg64(&code, a, .rax, .rdx);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        // Redundant REX stripped: `add eax, dword ptr [rsp+0x10]` (`03 44 24 10`).
        try testing.expect(mem.find(u8, code.items, "\x03\x44\x24\x10") != null);
        // `add rax, [r8+0x10]` (`49 03 40 10`) and `add rax, [rax+0x10]` (`48 03 40 10`).
        try testing.expect(mem.find(u8, code.items, "\x49\x03\x40\x10") != null);
        try testing.expect(mem.find(u8, code.items, "\x48\x03\x40\x10") != null);
        // Step 2 folded `add rsi, rdi; mov edx, [rsi]` across `jcc` (`48 01 fe` gone).
        try testing.expect(mem.find(u8, code.items, "\x48\x01\xfe") == null);
    }

    // 3. Negative: `tmp` live on the taken branch arm, 32-bit memory `cmp` (not decoded by `regalloc_decode`),
    //    64->32 narrowing on non-RSP base, 32->64 widening, or Win64 callee-saved `rsi` must NOT fold.
    {
        // 32-bit `cmp` from both plain 32-bit load and narrowed 64-bit `[rsp+0x10]` must stay unfolded.
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase32(&code, a, .r9, .rdi, 0);
        try x86.enc.cmpReg32(&code, a, .rax, .r9);
        try x86.enc.loadBase64(&code, a, .r8, .rsp, 0x10);
        try x86.enc.cmpReg32(&code, a, .rax, .r8);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\x44\x8b\x0f") != null);
        try testing.expect(mem.find(u8, code.items, "\x4c\x8b\x44\x24\x10") != null);
    }
    {
        // On Win64 (`win = true`), `rsi` is callee-saved so `mov rsi, [rdi+0x10]; add rax, rsi; ret` must NOT fold.
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase64(&code, a, .rsi, .rdi, 0x10);
        try x86.enc.addReg64(&code, a, .rax, .rsi);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = true });
        try testing.expect(mem.find(u8, code.items, "\x48\x8b\x77\x10") != null);
    }
    {
        // `r9` is read on the taken branch (`mov rax, r9; ret`).
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase64(&code, a, .r9, .rdi, 0x10);
        try x86.enc.cmpReg64(&code, a, .rsi, .r9);
        const jcc_pos = code.items.len;
        try x86.enc.jccRel32(&code, a, .b, 0);
        try x86.enc.movReg64(&code, a, .rax, .rsi);
        try x86.enc.ret(&code, a);
        const taken_pos = code.items.len;
        mem.writeInt(i32, code.items[jcc_pos + 2 ..][0..4], @intCast(taken_pos - (jcc_pos + 6)), .little);
        try x86.enc.movReg64(&code, a, .rax, .r9);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\x4c\x8b\x4f\x10") != null);
    }
    {
        // 64-bit load from arbitrary heap pointer `[rdi+0x10]` must NOT narrow to 32-bit `add eax, [rdi+0x10]`.
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase64(&code, a, .r9, .rdi, 0x10);
        try x86.enc.addReg32(&code, a, .rax, .r9);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\x4c\x8b\x4f\x10") != null);
    }
    {
        // 32-bit zero-extending load `mov r9d, [rdi+0x10]` must NOT widen into 64-bit `add rax, [rdi+0x10]`.
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase32(&code, a, .r9, .rdi, 0x10);
        try x86.enc.addReg64(&code, a, .rax, .r9);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\x44\x8b\x4f\x10") != null);
    }
}

test "x86 peephole folds dead-temp memory loads into cmp [mem], imm" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive: 64-bit spill `mov rcx, [rsp+0x10]; test rcx, rcx; je`,
    //    64-bit imm32 `mov r8, [rdi+8]; cmp r8, 0x12345678; jb`,
    //    32-bit imm8 `mov ecx, [r9+4]; cmp ecx, 5; jl`,
    //    and 8-bit `movzbl eax, [r8+4]; cmp eax, 200; jb` + `movzbl ecx, [rdi]; test rcx, rcx; je`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase64(&code, a, .rcx, .rsp, 0x10);
        try x86.enc.testReg64(&code, a, .rcx, .rcx);
        const j1 = code.items.len;
        try x86.enc.jccRel32(&code, a, .e, 0);
        try x86.enc.loadBase64(&code, a, .r10, .rdi, 8);
        try x86.enc.cmpImm64(&code, a, .r10, 0x12345678);
        const j2 = code.items.len;
        try x86.enc.jccRel32(&code, a, .b, 0);
        try x86.enc.loadBase32(&code, a, .rcx, .r9, 4);
        try x86.enc.cmpImm32(&code, a, .rcx, 5);
        const j3 = code.items.len;
        try x86.enc.jccRel32(&code, a, .l, 0);
        try x86.enc.loadBase8Z(&code, a, .rcx, .r8, 4);
        try x86.enc.cmpImm32(&code, a, .rcx, 200);
        const j4 = code.items.len;
        try x86.enc.jccRel32(&code, a, .b, 0);
        try x86.enc.loadBase8Z(&code, a, .rcx, .rdi, 0);
        try x86.enc.testReg64(&code, a, .rcx, .rcx);
        const j5 = code.items.len;
        try x86.enc.jccRel32(&code, a, .e, 0);
        try x86.enc.movImm32(&code, a, .rax, 1);
        try x86.enc.ret(&code, a);
        const done = code.items.len;
        for ([_]usize{ j1, j2, j3, j4, j5 }) |jp| {
            mem.writeInt(i32, code.items[jp + 2 ..][0..4], @intCast(done - (jp + 6)), .little);
        }
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\x48\x83\x7c\x24\x10\x00") != null);
        try testing.expect(mem.find(u8, code.items, "\x48\x81\x7f\x08\x78\x56\x34\x12") != null);
        try testing.expect(mem.find(u8, code.items, "\x41\x83\x79\x04\x05") != null);
        try testing.expect(mem.find(u8, code.items, "\x41\x80\x78\x04\xc8") != null);
        try testing.expect(mem.find(u8, code.items, "\x80\x3f\x00") != null);
    }

    // 2. Negative (independent fixtures so liveness never masks flag/immediate guards):
    //    (a) signed flag consumer on `movzbl` (`jl`),
    //    (b) negative immediate on `movzbl` (`-1`),
    //    (c) live register on fallthrough (`mov rax, rcx`).
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase8Z(&code, a, .rcx, .rdi, 0);
        try x86.enc.cmpImm32(&code, a, .rcx, 1);
        const j1 = code.items.len;
        try x86.enc.jccRel32(&code, a, .l, 0);
        try x86.enc.movImm32(&code, a, .rax, 1);
        try x86.enc.ret(&code, a);
        const done = code.items.len;
        mem.writeInt(i32, code.items[j1 + 2 ..][0..4], @intCast(done - (j1 + 6)), .little);
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\x0f\xb6\x0f") != null);
    }
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase8Z(&code, a, .rcx, .rdi, 1);
        try x86.enc.cmpImm32(&code, a, .rcx, -1);
        const j1 = code.items.len;
        try x86.enc.jccRel32(&code, a, .e, 0);
        try x86.enc.movImm32(&code, a, .rax, 1);
        try x86.enc.ret(&code, a);
        const done = code.items.len;
        mem.writeInt(i32, code.items[j1 + 2 ..][0..4], @intCast(done - (j1 + 6)), .little);
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\x0f\xb6\x4f\x01") != null);
    }
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase64(&code, a, .rcx, .rsp, 0x10);
        try x86.enc.testReg64(&code, a, .rcx, .rcx);
        const j1 = code.items.len;
        try x86.enc.jccRel32(&code, a, .e, 0);
        try x86.enc.movReg64(&code, a, .rax, .rcx);
        try x86.enc.ret(&code, a);
        const done = code.items.len;
        mem.writeInt(i32, code.items[j1 + 2 ..][0..4], @intCast(done - (j1 + 6)), .little);
        try x86.enc.movImm32(&code, a, .rax, 0);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\x48\x8b\x4c\x24\x10") != null);
    }
}

test "x86 peephole hoists mov zero ahead of non-reading cmp/test as xor zero" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive: `cmp rdx, rsi; mov edi, 0; setbe dil` -> `xor edi, edi; cmp rdx, rsi; setbe dil`,
    //    and two consecutive zero-moves (`mov r8d, 0; mov r9d, 0`) both hoist ahead of `test rcx, rcx`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.cmpReg64(&code, a, .rdx, .rsi);
        try x86.enc.movImm32(&code, a, .rdi, 0);
        try x86.enc.setccReg(&code, a, .be, .rdi);
        try x86.enc.testReg64(&code, a, .rcx, .rcx);
        try x86.enc.movImm32(&code, a, .r8, 0);
        try x86.enc.movImm32(&code, a, .r9, 0);
        try x86.enc.setccReg(&code, a, .ne, .r8);
        try x86.enc.cmovReg64(&code, a, .ne, .r9, .rsi);
        try x86.enc.addReg64(&code, a, .r8, .r9);
        try x86.enc.addReg64(&code, a, .r8, .rdi);
        try x86.enc.movReg64(&code, a, .rax, .r8);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        // `xor edi, edi; cmp rdx, rsi` (`31 ff 48 39 f2`)
        try testing.expect(mem.find(u8, code.items, "\x31\xff\x48\x39\xf2") != null);
        // `xor r8d, r8d; xor r9d, r9d; test rcx, rcx` (`45 31 c0 45 31 c9 48 85 c9`)
        try testing.expect(mem.find(u8, code.items, "\x45\x31\xc0\x45\x31\xc9\x48\x85\xc9") != null);
        // Zero remaining 5-byte `mov imm32=0` encodings (`bf 00..`, `41 b8 00..`, `41 b9 00..`).
        try testing.expect(mem.find(u8, code.items, "\xbf\x00\x00\x00\x00") == null);
        try testing.expect(mem.find(u8, code.items, "\x41\xb8\x00\x00\x00\x00") == null);
        try testing.expect(mem.find(u8, code.items, "\x41\xb9\x00\x00\x00\x00") == null);
    }

    // 2. Negative: `cmp` reading the zeroed register (`test rdi, rdi; mov edi, 0; sete dil`),
    //    `mov` at a branch target (`incoming != 0`), or a register-writing producer (`add rdx, rsi`)
    //    must NOT hoist `mov reg, 0`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.testReg64(&code, a, .rdi, .rdi);
        try x86.enc.movImm32(&code, a, .rdi, 0);
        try x86.enc.setccReg(&code, a, .e, .rdi);
        try x86.enc.addReg64(&code, a, .rdx, .rsi);
        try x86.enc.movImm32(&code, a, .r8, 0);
        try x86.enc.setccReg(&code, a, .e, .r8);
        try x86.enc.addReg64(&code, a, .rdi, .r8);
        try x86.enc.movReg64(&code, a, .rax, .rdi);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\xbf\x00\x00\x00\x00") != null);
        try testing.expect(mem.find(u8, code.items, "\x41\xb8\x00\x00\x00\x00") != null);
    }
    {
        // Branch jumping directly to `mov esi, 0` between `cmp` and `setcc` blocks hoisting.
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.testReg64(&code, a, .rdi, .rdi);
        const j1 = code.items.len;
        try x86.enc.jccRel32(&code, a, .e, 0);
        try x86.enc.cmpReg64(&code, a, .rdx, .rcx);
        const mid = code.items.len;
        mem.writeInt(i32, code.items[j1 + 2 ..][0..4], @intCast(mid - (j1 + 6)), .little);
        try x86.enc.movImm32(&code, a, .rsi, 0);
        try x86.enc.setccReg(&code, a, .e, .rsi);
        try x86.enc.movReg64(&code, a, .rax, .rsi);
        try x86.enc.ret(&code, a);

        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expect(mem.find(u8, code.items, "\xbe\x00\x00\x00\x00") != null);
    }
}

test "x86 peephole folds plain GPR loads into BMI1/BMI2 memory ops and mov+shl 1 into lea" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive BMI1/BMI2 folding: (a) `mov rax, [rdi+8]; rorx rax, rax, 7; ret` (self-overwrite live at `ret`) -> `rorx
    //    rax, [rdi+8], 7; ret` (b) `mov r10, [r8+r9*8]; shrx rdx, r10, rcx; ret` (dead volatile temp + SIB REX.X/B) -> `shrx
    //    rdx, [r8+r9*8], rcx; ret` (c) `mov r10, [rdi+0x10]; andn rax, rsi, r10; test rax, rax; je done; mov eax, 1;
    //    done: ret`
    //        folds load into `andn` AND eliminates the redundant `test rax, rax` via `matchVexFlagAlu`!
    //    (d) `mov r10, [rsp+0x10]; blsr eax, r10d; ret` (64-bit spill slot -> 32-bit `blsr`).
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase64(&code, a, .rax, .rdi, 8);
        try x86.enc.rorxImm64(&code, a, .rax, .rax, 7);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{ .bmi2 = true }, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0xc4, 0xe3, 0xfb, 0xf0, 0x47, 0x08, 0x07, 0xc3 }, code.items);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            if (CpuFeatures.native().bmi2) {
                var m = image.CompiledModule{};
                defer m.deinit(a);
                try m.bytes.appendSlice(a, code.items);
                m.code_len = @intCast(code.items.len);
                try m.fn_byte_offsets.append(a, 0);
                try m.fn_byte_lens.append(a, @intCast(code.items.len));
                try m.fn_frame_sizes.append(a, 0);
                var loaded = try jit.JitArena.load(a, &m);
                defer loaded.deinit();
                const run = try loaded.getFn(*const fn (*const [2]u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
                const pair = [2]u64{ 0x1111_2222_3333_4444, 0x0123_4567_89ab_cdef };
                try testing.expectEqual(math.rotr(u64, pair[1], 7), run(&pair));
            }
        }
    }
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadIndexed64(&code, a, .r10, .r8, .r9, .x8, 0);
        try x86.enc.shrxReg64(&code, a, .rdx, .r10, .rcx);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{ .bmi2 = true }, .strict, .{ .win = false });
        // `shrx rdx, [r8+r9*8], rcx; ret` (`c4 82 f3 f7 14 c8 c3`)
        try testing.expectEqualSlices(u8, &.{ 0xc4, 0x82, 0xf3, 0xf7, 0x14, 0xc8, 0xc3 }, code.items);
    }
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase64(&code, a, .r10, .rdi, 0x10);
        try x86.enc.andnReg64(&code, a, .rax, .rsi, .r10);
        try x86.enc.testReg64(&code, a, .rax, .rax);
        const j1 = code.items.len;
        try x86.enc.jccRel32(&code, a, .e, 0);
        try x86.enc.movImm32(&code, a, .rax, 1);
        const done = code.items.len;
        mem.writeInt(i32, code.items[j1 + 2 ..][0..4], @intCast(done - (j1 + 6)), .little);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{ .bmi1 = true }, .strict, .{ .win = false });
        // `andn rax, rsi, [rdi+0x10]` folded (`c4 e2 c8 f2 47 10`) AND `test rax, rax` (`48 85 c0`) eliminated.
        try testing.expect(mem.find(u8, code.items, "\xc4\xe2\xc8\xf2\x47\x10") != null);
        try testing.expect(mem.find(u8, code.items, "\x48\x85\xc0") == null);
    }
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase64(&code, a, .r10, .rsp, 0x10);
        try x86.enc.blsrReg32(&code, a, .rax, .r10);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{ .bmi1 = true }, .strict, .{ .win = false });
        // `blsr eax, [rsp+0x10]; ret` (`c4 e2 78 f3 4c 24 10 c3`)
        try testing.expectEqualSlices(u8, &.{ 0xc4, 0xe2, 0x78, 0xf3, 0x4c, 0x24, 0x10, 0xc3 }, code.items);
    }

    // 2. Negative BMI guards:
    //    (a) `src2 == ld.dst` (`mov rax, [rdi]; andn rax, rax, rax; ret`) must NOT fold.
    //    (b) Live `ld.dst` when `bmi.dst != ld.dst` (`mov rcx, [rdi]; bzhi rax, rcx, rsi; add rax, rcx; ret`).
    //    (c) 32-bit load into 64-bit BMI (`mov eax, [rdi]; rorx rax, rax, 3; ret`) must NOT fold.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase64(&code, a, .rax, .rdi, 0);
        try x86.enc.andnReg64(&code, a, .rax, .rax, .rax);
        try x86.enc.ret(&code, a);
        const before = try arena.allocator().dupe(u8, code.items);
        try optimize(arena.allocator(), a, &code, .{ .bmi1 = true }, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before, code.items);
    }
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase64(&code, a, .rcx, .rdi, 0);
        try x86.enc.bzhiReg64(&code, a, .rax, .rcx, .rsi);
        try x86.enc.addReg64(&code, a, .rax, .rcx);
        try x86.enc.ret(&code, a);
        const before = try arena.allocator().dupe(u8, code.items);
        try optimize(arena.allocator(), a, &code, .{ .bmi2 = true }, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before, code.items);
    }
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadBase32(&code, a, .rax, .rdi, 0);
        try x86.enc.rorxImm64(&code, a, .rax, .rax, 3);
        try x86.enc.ret(&code, a);
        const before = try arena.allocator().dupe(u8, code.items);
        try optimize(arena.allocator(), a, &code, .{ .bmi2 = true }, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before, code.items);
    }

    // 3. `mov dst, src; shl dst, 1` (`c1 /4 01` and `d1 /4`) and `mov dst, src; add dst, dst` -> `lea dst, [src +
    //    src]`.
    {
        // 64-bit `mov rax, rdi; shl rax, 1; ret` -> `lea rax, [rdi + rdi]; ret` (`48 8d 04 3f c3`).
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.movReg64(&code, a, .rax, .rdi);
        try x86.enc.shlImm64(&code, a, .rax, 1);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0x48, 0x8d, 0x04, 0x3f, 0xc3 }, code.items);

        // 32-bit `mov eax, ebp; shl eax, 1; ret` -> `lea eax, [rbp + rbp + 0]; ret` (`8d 44 2d 00 c3`).
        var c32: ArrayListUnmanaged(u8) = .empty;
        defer c32.deinit(a);
        try x86.enc.movReg32(&c32, a, .rax, .rbp);
        try x86.enc.shlImm32(&c32, a, .rax, 1);
        try x86.enc.ret(&c32, a);
        try optimize(arena.allocator(), a, &c32, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0x8d, 0x44, 0x2d, 0x00, 0xc3 }, c32.items);

        // `mov rdx, rsi; add rdx, rdx; mov rax, rdx; ret` -> `lea rax, [rsi + rsi]; ret` (`48 8d 04 36 c3`) or `lea
        // rdx, [rsi + rsi]`.
        var cadd: ArrayListUnmanaged(u8) = .empty;
        defer cadd.deinit(a);
        try x86.enc.movReg64(&cadd, a, .rax, .rsi);
        try x86.enc.addReg64(&cadd, a, .rax, .rax);
        try x86.enc.ret(&cadd, a);
        try optimize(arena.allocator(), a, &cadd, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0x48, 0x8d, 0x04, 0x36, 0xc3 }, cadd.items);

        if (comptime @import("builtin").cpu.arch == .x86_64) {
            var m = image.CompiledModule{};
            defer m.deinit(a);
            try m.bytes.appendSlice(a, code.items);
            m.code_len = @intCast(code.items.len);
            try m.fn_byte_offsets.append(a, 0);
            try m.fn_byte_lens.append(a, @intCast(code.items.len));
            try m.fn_frame_sizes.append(a, 0);
            var loaded = try jit.JitArena.load(a, &m);
            defer loaded.deinit();
            const run = try loaded.getFn(*const fn (u64) callconv(.{ .x86_64_sysv = .{} }) u64, 0);
            try testing.expectEqual(@as(u64, 0x2468_acf0_1357_9bde), run(0x1234_5678_09ab_cdef));
        }
    }

    // 4. Negative `mov + shl` guards: live flags after `shl`, `mov r32` + `shl r64, 1`, and `shl $2`.
    {
        // Live flags: `mov rax, rdi; shl rax, 1; setc al; ret` must NOT fold.
        var live_flags: ArrayListUnmanaged(u8) = .empty;
        defer live_flags.deinit(a);
        try x86.enc.movReg64(&live_flags, a, .rax, .rdi);
        try x86.enc.shlImm64(&live_flags, a, .rax, 1);
        try x86.enc.setccReg(&live_flags, a, .b, .rax);
        try x86.enc.ret(&live_flags, a);
        const before = try arena.allocator().dupe(u8, live_flags.items);
        try optimize(arena.allocator(), a, &live_flags, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before, live_flags.items);

        // Width mismatch: `mov eax, edi; shl rax, 1; ret` must NOT fold.
        var mismatch: ArrayListUnmanaged(u8) = .empty;
        defer mismatch.deinit(a);
        try x86.enc.movReg32(&mismatch, a, .rax, .rdi);
        try x86.enc.shlImm64(&mismatch, a, .rax, 1);
        try x86.enc.ret(&mismatch, a);
        const before_m = try arena.allocator().dupe(u8, mismatch.items);
        try optimize(arena.allocator(), a, &mismatch, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_m, mismatch.items);
    }
}

test "x86 peephole eliminates redundant same-value rsp stack-slot stores" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Load-then-store-back (`mov r8, [rsp+8]; mov [rsp+8], r8; mov rax, r8; ret`) kills the redundant store.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.loadRsp64(&code, a, .r8, 8);
        try x86.enc.storeRsp64(&code, a, .r8, 8);
        try x86.enc.movReg64(&code, a, .rax, .r8);
        try x86.enc.ret(&code, a);
        var want: ArrayListUnmanaged(u8) = .empty;
        defer want.deinit(a);
        try x86.enc.loadRsp64(&want, a, .rax, 8);
        try x86.enc.ret(&want, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, want.items, code.items);
    }

    // 2. Duplicate immediate store (`movq [rsp+8], 7; mov rax, [rsp+16]; movq [rsp+8], 7; ret`) kills the second store.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.storeImmBase64(&code, a, .rsp, 8, 7);
        try x86.enc.loadRsp64(&code, a, .rax, 16);
        try x86.enc.storeImmBase64(&code, a, .rsp, 8, 7);
        try x86.enc.ret(&code, a);
        var want: ArrayListUnmanaged(u8) = .empty;
        defer want.deinit(a);
        try x86.enc.storeImmBase64(&want, a, .rsp, 8, 7);
        try x86.enc.loadRsp64(&want, a, .rax, 16);
        try x86.enc.ret(&want, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, want.items, code.items);
    }

    // 3. Negative controls: modifying the register (`add r8, 1`) or storing through an aliased pointer (`mov [rdi],
    //    r9`) between the load and store-back MUST preserve the store.
    {
        var clobbered: ArrayListUnmanaged(u8) = .empty;
        defer clobbered.deinit(a);
        try x86.enc.loadRsp64(&clobbered, a, .r8, 8);
        try x86.enc.addImm64(&clobbered, a, .r8, 1);
        try x86.enc.storeRsp64(&clobbered, a, .r8, 8);
        try x86.enc.movReg64(&clobbered, a, .rax, .r8);
        try x86.enc.ret(&clobbered, a);
        try optimize(arena.allocator(), a, &clobbered, .{}, .strict, .{ .win = false });
        // Store must remain (`4c 89 44 24 08`).
        try testing.expect(mem.indexOf(u8, clobbered.items, &.{ 0x4c, 0x89, 0x44, 0x24, 0x08 }) != null);

        var aliased: ArrayListUnmanaged(u8) = .empty;
        defer aliased.deinit(a);
        try x86.enc.loadRsp64(&aliased, a, .r8, 8);
        try x86.enc.storeBase64(&aliased, a, .r9, .rdi, 0);
        try x86.enc.storeRsp64(&aliased, a, .r8, 8);
        try x86.enc.movReg64(&aliased, a, .rax, .r8);
        try x86.enc.ret(&aliased, a);
        try optimize(arena.allocator(), a, &aliased, .{}, .strict, .{ .win = false });
        try testing.expect(mem.indexOf(u8, aliased.items, &.{ 0x4c, 0x89, 0x44, 0x24, 0x08 }) != null);
    }
}

test "peephole folds mov+extend and zero+imm-alu chains with liveness and encoding guards" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. `mov rdi, rax; movsxd rdi, edi; mov rax, rdi; ret` -> `movsxd rax, eax; ret` (`48 63 c0 c3`, chained with
    //    `deadMovePass` or `movsxd rdi, eax; mov rax, rdi; ret`).
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.movReg64(&code, a, .rdi, .rax);
        try x86.enc.movsxd(&code, a, .rdi, .rdi);
        try x86.enc.movReg64(&code, a, .rax, .rdi);
        try x86.enc.ret(&code, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0x48, 0x63, 0xf8, 0x48, 0x89, 0xf8, 0xc3 }, code.items);
    }

    // 2. `mov rdi, rax; movzx r15d, dil; mov rax, r15; ret` folds `movzx r15d, al` when `rdi` dies,
    //    and preserves `mov` when `rdi` stays live.
    {
        var dead_tmp: ArrayListUnmanaged(u8) = .empty;
        defer dead_tmp.deinit(a);
        try x86.enc.movReg64(&dead_tmp, a, .rdi, .rax);
        try x86.enc.movzx8(&dead_tmp, a, .r15, .rdi);
        try x86.enc.movReg64(&dead_tmp, a, .rax, .r15);
        try x86.enc.ret(&dead_tmp, a);
        try optimize(arena.allocator(), a, &dead_tmp, .{}, .strict, .{ .win = false });
        // `movzx r15d, al` (`44 0f b6 f8`), `mov rax, r15` (`4c 89 f8`), `ret` (`c3`).
        try testing.expectEqualSlices(u8, &.{ 0x44, 0x0f, 0xb6, 0xf8, 0x4c, 0x89, 0xf8, 0xc3 }, dead_tmp.items);

        var live_tmp: ArrayListUnmanaged(u8) = .empty;
        defer live_tmp.deinit(a);
        try x86.enc.movReg64(&live_tmp, a, .rdi, .rax);
        try x86.enc.movzx8(&live_tmp, a, .r15, .rdi);
        try x86.enc.addReg64(&live_tmp, a, .rdi, .r15);
        try x86.enc.movReg64(&live_tmp, a, .rax, .rdi);
        try x86.enc.ret(&live_tmp, a);
        const before = try arena.allocator().dupe(u8, live_tmp.items);
        try optimize(arena.allocator(), a, &live_tmp, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before, live_tmp.items);
    }

    // 3. 32-bit `mov eax, edi; movzx eax, al; ret` -> `movzx eax, dil; ret` (`40 0f b6 c7 c3`, REX required for `dil`),
    //    and `movzx eax, ah` (no REX, high-byte source) must NOT fold.
    {
        var dil_code: ArrayListUnmanaged(u8) = .empty;
        defer dil_code.deinit(a);
        try x86.enc.movReg32(&dil_code, a, .rax, .rdi);
        try x86.enc.movzx8(&dil_code, a, .rax, .rax);
        try x86.enc.ret(&dil_code, a);
        try optimize(arena.allocator(), a, &dil_code, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0x40, 0x0f, 0xb6, 0xc7, 0xc3 }, dil_code.items);

        // `mov rcx, rdi; movzx eax, ch; ret` (`48 89 f9`, `0f b6 c5`, `c3`): `ch` reads bits 8..15, never fold.
        var ah_code: ArrayListUnmanaged(u8) = .empty;
        defer ah_code.deinit(a);
        try ah_code.appendSlice(a, &.{ 0x48, 0x89, 0xf9, 0x0f, 0xb6, 0xc5, 0xc3 });
        const before = try arena.allocator().dupe(u8, ah_code.items);
        try optimize(arena.allocator(), a, &ah_code, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before, ah_code.items);
    }

    // 4. `movsx8`/`movsx16`/`movzx16` fold across `mov`.
    {
        var sx: ArrayListUnmanaged(u8) = .empty;
        defer sx.deinit(a);
        try x86.enc.movReg64(&sx, a, .rdi, .rsi);
        try x86.enc.movsx16(&sx, a, .rax, .rdi);
        try x86.enc.ret(&sx, a);
        try optimize(arena.allocator(), a, &sx, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0x48, 0x0f, 0xbf, 0xc6, 0xc3 }, sx.items);
    }

    // 5. `xor r14d, r14d; add r14, 1` -> `mov r14d, 1`, `xor eax, eax; sub rax, 1` -> `mov rax, -1`,
    //    and 32-bit `xor eax, eax; sub eax, -2147483648` -> `mov eax, 0x80000000`.
    {
        var inc: ArrayListUnmanaged(u8) = .empty;
        defer inc.deinit(a);
        try x86.enc.xorReg32(&inc, a, .r14, .r14);
        try x86.enc.addImm64(&inc, a, .r14, 1);
        try x86.enc.movReg64(&inc, a, .rax, .r14);
        try x86.enc.ret(&inc, a);
        try optimize(arena.allocator(), a, &inc, .{}, .strict, .{ .win = false });
        // `mov r14d, 1` (`41 be 01 00 00 00`), `mov rax, r14` (`4c 89 f0`), `ret` (`c3`).
        try testing.expectEqualSlices(u8, &.{ 0x41, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xf0, 0xc3 }, inc.items);

        var neg: ArrayListUnmanaged(u8) = .empty;
        defer neg.deinit(a);
        try x86.enc.xorReg32(&neg, a, .rax, .rax);
        try x86.enc.subImm64(&neg, a, .rax, 1);
        try x86.enc.ret(&neg, a);
        try optimize(arena.allocator(), a, &neg, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3 }, neg.items);

        var sub32_min: ArrayListUnmanaged(u8) = .empty;
        defer sub32_min.deinit(a);
        try x86.enc.xorReg32(&sub32_min, a, .rax, .rax);
        try x86.enc.subImm32(&sub32_min, a, .rax, math.minInt(i32));
        try x86.enc.ret(&sub32_min, a);
        try optimize(arena.allocator(), a, &sub32_min, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0xb8, 0x00, 0x00, 0x00, 0x80, 0xc3 }, sub32_min.items);
    }

    // 6. Negative zero+imm guards: 64-bit `sub rax, minInt(i32)` (`+2^31` overflows signed i32), live flags, and `adc`.
    {
        var sub64_min: ArrayListUnmanaged(u8) = .empty;
        defer sub64_min.deinit(a);
        try x86.enc.xorReg32(&sub64_min, a, .rax, .rax);
        try x86.enc.subImm64(&sub64_min, a, .rax, math.minInt(i32));
        try x86.enc.ret(&sub64_min, a);
        const before_min = try arena.allocator().dupe(u8, sub64_min.items);
        try optimize(arena.allocator(), a, &sub64_min, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_min, sub64_min.items);

        var live_flags: ArrayListUnmanaged(u8) = .empty;
        defer live_flags.deinit(a);
        try x86.enc.xorReg32(&live_flags, a, .rax, .rax);
        try x86.enc.addImm64(&live_flags, a, .rax, 1);
        try x86.enc.setccReg(&live_flags, a, .e, .rax);
        try x86.enc.ret(&live_flags, a);
        const before_lf = try arena.allocator().dupe(u8, live_flags.items);
        try optimize(arena.allocator(), a, &live_flags, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_lf, live_flags.items);

        // `xor eax, eax; adc rax, 1; ret` (`31 c0`, `48 83 d0 01`, `c3`): reads CF, must NOT fold.
        var adc_code: ArrayListUnmanaged(u8) = .empty;
        defer adc_code.deinit(a);
        try adc_code.appendSlice(a, &.{ 0x31, 0xc0, 0x48, 0x83, 0xd0, 0x01, 0xc3 });
        const before_adc = try arena.allocator().dupe(u8, adc_code.items);
        try optimize(arena.allocator(), a, &adc_code, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_adc, adc_code.items);
    }
}

test "peephole folds dead-destination mov into adjacent reg/imm cmp and test" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. `mov rdi, rax; cmp rdi, 1; sete al; ret` -> `cmp rax, 1; sete al; ret`.
    {
        var code: ArrayListUnmanaged(u8) = .empty;
        defer code.deinit(a);
        try x86.enc.movReg64(&code, a, .rdi, .rax);
        try x86.enc.cmpImm64(&code, a, .rdi, 1);
        try x86.enc.setccReg(&code, a, .e, .rax);
        try x86.enc.ret(&code, a);
        var want: ArrayListUnmanaged(u8) = .empty;
        defer want.deinit(a);
        try x86.enc.cmpImm64(&want, a, .rax, 1);
        try x86.enc.setccReg(&want, a, .e, .rax);
        try x86.enc.ret(&want, a);
        try optimize(arena.allocator(), a, &code, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, want.items, code.items);
    }

    // 2. `mov rsi, rax; cmp rsi, rbx; seta al; ret` -> `cmp rax, rbx; seta al; ret` (plus RHS replacement preserving
    //    `cmp` operand order).
    {
        var c39: ArrayListUnmanaged(u8) = .empty;
        defer c39.deinit(a);
        try x86.enc.movReg64(&c39, a, .rsi, .rax);
        try x86.enc.cmpReg64(&c39, a, .rsi, .rbx);
        try x86.enc.setccReg(&c39, a, .a, .rax);
        try x86.enc.ret(&c39, a);
        var want39: ArrayListUnmanaged(u8) = .empty;
        defer want39.deinit(a);
        try x86.enc.cmpReg64(&want39, a, .rax, .rbx);
        try x86.enc.setccReg(&want39, a, .a, .rax);
        try x86.enc.ret(&want39, a);
        try optimize(arena.allocator(), a, &c39, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, want39.items, c39.items);

        // `mov rdi, rdx; cmp rbx, rdi; setl al; ret` (rhs replacement) -> `cmp rbx, rdx; setl al; ret`.
        var c_rhs: ArrayListUnmanaged(u8) = .empty;
        defer c_rhs.deinit(a);
        try x86.enc.movReg64(&c_rhs, a, .rdi, .rdx);
        try x86.enc.cmpReg64(&c_rhs, a, .rbx, .rdi);
        try x86.enc.setccReg(&c_rhs, a, .l, .rax);
        try x86.enc.ret(&c_rhs, a);
        var want_rhs: ArrayListUnmanaged(u8) = .empty;
        defer want_rhs.deinit(a);
        try x86.enc.cmpReg64(&want_rhs, a, .rbx, .rdx);
        try x86.enc.setccReg(&want_rhs, a, .l, .rax);
        try x86.enc.ret(&want_rhs, a);
        try optimize(arena.allocator(), a, &c_rhs, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, want_rhs.items, c_rhs.items);
    }

    // 3. `mov edi, edx; cmp edi, 14; sete al; ret` and `mov rdi, rsi; test rdi, 0x100; setne al; ret` both fold.
    {
        var c32: ArrayListUnmanaged(u8) = .empty;
        defer c32.deinit(a);
        try x86.enc.movReg32(&c32, a, .rdi, .rdx);
        try x86.enc.cmpImm32(&c32, a, .rdi, 14);
        try x86.enc.setccReg(&c32, a, .e, .rax);
        try x86.enc.ret(&c32, a);
        var want32: ArrayListUnmanaged(u8) = .empty;
        defer want32.deinit(a);
        try x86.enc.cmpImm32(&want32, a, .rdx, 14);
        try x86.enc.setccReg(&want32, a, .e, .rax);
        try x86.enc.ret(&want32, a);
        try optimize(arena.allocator(), a, &c32, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, want32.items, c32.items);

        var timm: ArrayListUnmanaged(u8) = .empty;
        defer timm.deinit(a);
        try x86.enc.movReg64(&timm, a, .rdi, .rsi);
        try x86.enc.testImm64(&timm, a, .rdi, 0x100);
        try x86.enc.setccReg(&timm, a, .ne, .rax);
        try x86.enc.ret(&timm, a);
        var want_t: ArrayListUnmanaged(u8) = .empty;
        defer want_t.deinit(a);
        try x86.enc.testImm64(&want_t, a, .rsi, 0x100);
        try x86.enc.setccReg(&want_t, a, .ne, .rax);
        try x86.enc.ret(&want_t, a);
        try optimize(arena.allocator(), a, &timm, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, want_t.items, timm.items);
    }

    // 4. Negative controls: 32-bit zero-extending `mov edi, edx; cmp rdi, 1` must NOT fold, and live `dst` stays.
    {
        var mismatch: ArrayListUnmanaged(u8) = .empty;
        defer mismatch.deinit(a);
        try x86.enc.movReg32(&mismatch, a, .rdi, .rdx);
        try x86.enc.cmpImm64(&mismatch, a, .rdi, 1);
        try x86.enc.setccReg(&mismatch, a, .e, .rax);
        try x86.enc.ret(&mismatch, a);
        const before_m = try arena.allocator().dupe(u8, mismatch.items);
        try optimize(arena.allocator(), a, &mismatch, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_m, mismatch.items);

        var live_dst: ArrayListUnmanaged(u8) = .empty;
        defer live_dst.deinit(a);
        try x86.enc.movReg64(&live_dst, a, .rax, .rdi);
        try x86.enc.cmpImm64(&live_dst, a, .rax, 1);
        try x86.enc.cmovReg64(&live_dst, a, .e, .rax, .rsi);
        try x86.enc.ret(&live_dst, a);
        const before_l = try arena.allocator().dupe(u8, live_dst.items);
        try optimize(arena.allocator(), a, &live_dst, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_l, live_dst.items);
    }
}

test "x86 peephole folds shl+add, lea+add, and mov+lea chains into indexed lea and memory ops" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. 64-bit & 32-bit `shl dst, 1|2|3; add dst, base; ret` -> `lea dst, [base + dst * scale]; ret`
    //    (including `base == rsp` and `base == rbp` in 64-bit mode).
    {
        var c64: ArrayListUnmanaged(u8) = .empty;
        defer c64.deinit(a);
        try x86.enc.shlImm64(&c64, a, .rax, 3);
        try x86.enc.addReg64(&c64, a, .rax, .rbp);
        try x86.enc.ret(&c64, a);
        var w64: ArrayListUnmanaged(u8) = .empty;
        defer w64.deinit(a);
        try x86.enc.leaIndexed64(&w64, a, .rax, .rbp, .rax, .x8, 0);
        try x86.enc.ret(&w64, a);
        try optimize(arena.allocator(), a, &c64, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w64.items, c64.items);

        var c_rsp: ArrayListUnmanaged(u8) = .empty;
        defer c_rsp.deinit(a);
        try x86.enc.shlImm64(&c_rsp, a, .rax, 3);
        try x86.enc.addReg64(&c_rsp, a, .rax, .rsp);
        try x86.enc.ret(&c_rsp, a);
        var w_rsp: ArrayListUnmanaged(u8) = .empty;
        defer w_rsp.deinit(a);
        try x86.enc.leaIndexed64(&w_rsp, a, .rax, .rsp, .rax, .x8, 0);
        try x86.enc.ret(&w_rsp, a);
        try optimize(arena.allocator(), a, &c_rsp, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w_rsp.items, c_rsp.items);

        var c32: ArrayListUnmanaged(u8) = .empty;
        defer c32.deinit(a);
        try x86.enc.shlImm32(&c32, a, .rax, 2);
        try x86.enc.addReg32(&c32, a, .rax, .rsi);
        try x86.enc.ret(&c32, a);
        var w32: ArrayListUnmanaged(u8) = .empty;
        defer w32.deinit(a);
        try x86.enc.leaIndexed32(&w32, a, .rax, .rsi, .rax, .x4, 0);
        try x86.enc.ret(&w32, a);
        try optimize(arena.allocator(), a, &c32, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w32.items, c32.items);
    }

    // 2. `lea rax, [rsp + 16]; add rax, rdi; ret` and `rsp` index swap (`lea rax, [rdi + 16]; add rax, rsp; ret`).
    {
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.leaBase64(&c, a, .rax, .rsp, 16);
        try x86.enc.addReg64(&c, a, .rax, .rdi);
        try x86.enc.ret(&c, a);
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.leaIndexed64(&w, a, .rax, .rsp, .rdi, .x1, 16);
        try x86.enc.ret(&w, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);

        var c_swap: ArrayListUnmanaged(u8) = .empty;
        defer c_swap.deinit(a);
        try x86.enc.leaBase64(&c_swap, a, .rax, .rdi, 16);
        try x86.enc.addReg64(&c_swap, a, .rax, .rsp);
        try x86.enc.ret(&c_swap, a);
        try optimize(arena.allocator(), a, &c_swap, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c_swap.items);
    }

    // 3. Full 4-instruction chain: `mov rdi, r8; shl rdi, 3; add rdi, rsi; mov rax, [rdi]; ret`
    //    collapses all the way to `mov rax, [rsi + r8*8]; ret`.
    {
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.movReg64(&c, a, .rdi, .r8);
        try x86.enc.shlImm64(&c, a, .rdi, 3);
        try x86.enc.addReg64(&c, a, .rdi, .rsi);
        try x86.enc.loadBase64(&c, a, .rax, .rdi, 0);
        try x86.enc.ret(&c, a);
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.loadIndexed64(&w, a, .rax, .rsi, .r8, .x8, 0);
        try x86.enc.ret(&w, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }

    // 4. Negative controls: live flags (`setb`) block `shl+add` and `lea+add`; self-add `shl rax, 1; add rax, rax`
    //    must NOT become `lea [rax + rax*2]`.
    {
        var live_flags: ArrayListUnmanaged(u8) = .empty;
        defer live_flags.deinit(a);
        try x86.enc.shlImm64(&live_flags, a, .rax, 3);
        try x86.enc.addReg64(&live_flags, a, .rax, .rsi);
        try x86.enc.setccReg(&live_flags, a, .b, .rax);
        try x86.enc.ret(&live_flags, a);
        const before_f = try arena.allocator().dupe(u8, live_flags.items);
        try optimize(arena.allocator(), a, &live_flags, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_f, live_flags.items);

        var lea_flags: ArrayListUnmanaged(u8) = .empty;
        defer lea_flags.deinit(a);
        try x86.enc.leaBase64(&lea_flags, a, .rax, .rsp, 16);
        try x86.enc.addReg64(&lea_flags, a, .rax, .rdi);
        try x86.enc.setccReg(&lea_flags, a, .b, .rax);
        try x86.enc.ret(&lea_flags, a);
        const before_lf = try arena.allocator().dupe(u8, lea_flags.items);
        try optimize(arena.allocator(), a, &lea_flags, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_lf, lea_flags.items);

        var self_add: ArrayListUnmanaged(u8) = .empty;
        defer self_add.deinit(a);
        try x86.enc.shlImm64(&self_add, a, .rax, 1);
        try x86.enc.addReg64(&self_add, a, .rax, .rax);
        try x86.enc.ret(&self_add, a);
        const before_s = try arena.allocator().dupe(u8, self_add.items);
        try optimize(arena.allocator(), a, &self_add, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_s, self_add.items);
    }

    // 5. `shl r, k; lea dst, [base + r*1 + disp]` (and swapped `[r + base*1 + disp]`) -> scaled `lea`,
    //    plus `lea tmp, [rsp + disp]; add dst, tmp` (dead `tmp`) -> `lea dst, [rsp + dst*1 + disp]`.
    {
        // 5a: `shl rdi, 1; lea rdi, [rsi + rdi*1 - 0x30]; mov rax, rdi; ret` -> `lea rax, [rsi + rdi*2 - 0x30]; ret`
        var c1: ArrayListUnmanaged(u8) = .empty;
        defer c1.deinit(a);
        try x86.enc.shlImm64(&c1, a, .rdi, 1);
        try x86.enc.leaIndexed64(&c1, a, .rdi, .rsi, .rdi, .x1, -0x30);
        try x86.enc.movReg64(&c1, a, .rax, .rdi);
        try x86.enc.ret(&c1, a);
        var w1: ArrayListUnmanaged(u8) = .empty;
        defer w1.deinit(a);
        try x86.enc.leaIndexed64(&w1, a, .rax, .rsi, .rdi, .x2, -0x30);
        try x86.enc.ret(&w1, a);
        try optimize(arena.allocator(), a, &c1, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w1.items, c1.items);

        // 5b: `shl rdi, 3; lea rdi, [rdi + r12*1 - 0x18]; mov rax, rdi; ret` -> `lea rax, [r12 + rdi*8 - 0x18]; ret`
        var c2: ArrayListUnmanaged(u8) = .empty;
        defer c2.deinit(a);
        try x86.enc.shlImm64(&c2, a, .rdi, 3);
        try x86.enc.leaIndexed64(&c2, a, .rdi, .rdi, .r12, .x1, -0x18);
        try x86.enc.movReg64(&c2, a, .rax, .rdi);
        try x86.enc.ret(&c2, a);
        var w2: ArrayListUnmanaged(u8) = .empty;
        defer w2.deinit(a);
        try x86.enc.leaIndexed64(&w2, a, .rax, .r12, .rdi, .x8, -0x18);
        try x86.enc.ret(&w2, a);
        try optimize(arena.allocator(), a, &c2, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w2.items, c2.items);

        // 5c: `shl rdi, 3; lea rax, [rdx + rdi*1]; ret` (`rdi` dead at `ret`)
        var c3: ArrayListUnmanaged(u8) = .empty;
        defer c3.deinit(a);
        try x86.enc.shlImm64(&c3, a, .rdi, 3);
        try x86.enc.leaIndexed64(&c3, a, .rax, .rdx, .rdi, .x1, 0);
        try x86.enc.ret(&c3, a);
        var w3: ArrayListUnmanaged(u8) = .empty;
        defer w3.deinit(a);
        try x86.enc.leaIndexed64(&w3, a, .rax, .rdx, .rdi, .x8, 0);
        try x86.enc.ret(&w3, a);
        try optimize(arena.allocator(), a, &c3, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w3.items, c3.items);

        // 5d: `lea r10, [rsp + 0x10]; add rdx, r10; mov rax, rdx; ret` (`r10` dead at `ret`)
        var c4: ArrayListUnmanaged(u8) = .empty;
        defer c4.deinit(a);
        try x86.enc.leaBase64(&c4, a, .r10, .rsp, 0x10);
        try x86.enc.addReg64(&c4, a, .rdx, .r10);
        try x86.enc.movReg64(&c4, a, .rax, .rdx);
        try x86.enc.ret(&c4, a);
        var w4: ArrayListUnmanaged(u8) = .empty;
        defer w4.deinit(a);
        try x86.enc.leaIndexed64(&w4, a, .rdx, .rsp, .rdx, .x1, 0x10);
        try x86.enc.movReg64(&w4, a, .rax, .rdx);
        try x86.enc.ret(&w4, a);
        try optimize(arena.allocator(), a, &c4, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w4.items, c4.items);

        // 5e: Negative controls: live `rdi` after `shl+lea`, live `r10` after `lea+add`, and non-x1 scale.
        var live_sh: ArrayListUnmanaged(u8) = .empty;
        defer live_sh.deinit(a);
        try x86.enc.shlImm64(&live_sh, a, .rdi, 3);
        try x86.enc.leaIndexed64(&live_sh, a, .rcx, .rdx, .rdi, .x1, 0);
        try x86.enc.addReg64(&live_sh, a, .rcx, .rdi);
        try x86.enc.movReg64(&live_sh, a, .rax, .rcx);
        try x86.enc.ret(&live_sh, a);
        try optimize(arena.allocator(), a, &live_sh, .{}, .strict, .{ .win = false });
        // `shl rdi, 3` (`48 c1 e7 03`) MUST remain because `rdi` is read again by `add rcx, rdi`.
        try testing.expect(mem.indexOf(u8, live_sh.items, "\x48\xc1\xe7\x03") != null);

        var live_tmp: ArrayListUnmanaged(u8) = .empty;
        defer live_tmp.deinit(a);
        try x86.enc.leaBase64(&live_tmp, a, .r10, .rsp, 0x10);
        try x86.enc.addReg64(&live_tmp, a, .rdx, .r10);
        try x86.enc.addReg64(&live_tmp, a, .rdx, .r10);
        try x86.enc.movReg64(&live_tmp, a, .rax, .rdx);
        try x86.enc.ret(&live_tmp, a);
        try optimize(arena.allocator(), a, &live_tmp, .{}, .strict, .{ .win = false });
        // `lea r10, [rsp+0x10]` (`4c 8d 54 24 10`) MUST remain because `r10` is read a second time.
        try testing.expect(mem.indexOf(u8, live_tmp.items, "\x4c\x8d\x54\x24\x10") != null);

        var non_x1: ArrayListUnmanaged(u8) = .empty;
        defer non_x1.deinit(a);
        try x86.enc.shlImm64(&non_x1, a, .rdi, 1);
        try x86.enc.leaIndexed64(&non_x1, a, .rax, .rsi, .rdi, .x2, 0);
        try x86.enc.ret(&non_x1, a);
        const before_nx = try arena.allocator().dupe(u8, non_x1.items);
        try optimize(arena.allocator(), a, &non_x1, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_nx, non_x1.items);

        // Aliased `[rdi + rdi]` must NOT fold with `shl rdi, 1`.
        var alias_lea: ArrayListUnmanaged(u8) = .empty;
        defer alias_lea.deinit(a);
        try x86.enc.shlImm64(&alias_lea, a, .rdi, 1);
        try x86.enc.leaIndexed64(&alias_lea, a, .rax, .rdi, .rdi, .x1, 0);
        try x86.enc.ret(&alias_lea, a);
        const before_al = try arena.allocator().dupe(u8, alias_lea.items);
        try optimize(arena.allocator(), a, &alias_lea, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_al, alias_lea.items);

        // Live flags after `shl+lea` and after `lea tmp + add dst, tmp` block both rewrites.
        var shl_lea_fl: ArrayListUnmanaged(u8) = .empty;
        defer shl_lea_fl.deinit(a);
        try x86.enc.shlImm64(&shl_lea_fl, a, .rdi, 1);
        try x86.enc.leaIndexed64(&shl_lea_fl, a, .rdi, .rsi, .rdi, .x1, -0x30);
        try x86.enc.setccReg(&shl_lea_fl, a, .b, .rax);
        try x86.enc.ret(&shl_lea_fl, a);
        const before_slf = try arena.allocator().dupe(u8, shl_lea_fl.items);
        try optimize(arena.allocator(), a, &shl_lea_fl, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_slf, shl_lea_fl.items);

        var lea_add_fl: ArrayListUnmanaged(u8) = .empty;
        defer lea_add_fl.deinit(a);
        try x86.enc.leaBase64(&lea_add_fl, a, .r10, .rsp, 0x10);
        try x86.enc.addReg64(&lea_add_fl, a, .rdx, .r10);
        try x86.enc.setccReg(&lea_add_fl, a, .b, .rax);
        try x86.enc.ret(&lea_add_fl, a);
        const before_laf = try arena.allocator().dupe(u8, lea_add_fl.items);
        try optimize(arena.allocator(), a, &lea_add_fl, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_laf, lea_add_fl.items);

        // Under Win64 ABI (`.win = true`), `rdi` is callee-saved (live across `ret`), blocking `gprDead`.
        var win_sh: ArrayListUnmanaged(u8) = .empty;
        defer win_sh.deinit(a);
        try x86.enc.shlImm64(&win_sh, a, .rdi, 3);
        try x86.enc.leaIndexed64(&win_sh, a, .rax, .rdx, .rdi, .x1, 0);
        try x86.enc.ret(&win_sh, a);
        const before_ws = try arena.allocator().dupe(u8, win_sh.items);
        try optimize(arena.allocator(), a, &win_sh, .{}, .strict, .{ .win = true });
        try testing.expectEqualSlices(u8, before_ws, win_sh.items);

        // `rsp` as `add` destination must never become an indexed `lea` index register.
        var rsp_idx: ArrayListUnmanaged(u8) = .empty;
        defer rsp_idx.deinit(a);
        try x86.enc.leaBase64(&rsp_idx, a, .r10, .rdi, 0x10);
        try x86.enc.addReg64(&rsp_idx, a, .rsp, .r10);
        try x86.enc.ret(&rsp_idx, a);
        const before_ri = try arena.allocator().dupe(u8, rsp_idx.items);
        try optimize(arena.allocator(), a, &rsp_idx, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_ri, rsp_idx.items);
    }
}

test "x86 peephole redundantZeroAndCopyPass propagates across single-pred forward branches and test zero" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Single-predecessor forward `jae` target drops redundant `xor ebx, ebx` and redirects branch.
    {
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.xorReg32(&c, a, .rbx, .rbx);
        try x86.enc.cmpReg64(&c, a, .rbx, .rsi);
        try x86.enc.jccRel32(&c, a, .ae, 0);
        const j_end = c.items.len;
        try x86.enc.movReg64(&c, a, .rax, .rsi);
        try x86.enc.ret(&c, a);
        try image.patch(&c, j_end, @intCast(c.items.len));
        try x86.enc.xorReg32(&c, a, .rbx, .rbx);
        try x86.enc.movReg64(&c, a, .rax, .rbx);
        try x86.enc.ret(&c, a);

        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.xorReg32(&w, a, .rbx, .rbx);
        try x86.enc.cmpReg64(&w, a, .rbx, .rsi);
        try x86.enc.jccRel8(&w, a, .ae, 4);
        try x86.enc.movReg64(&w, a, .rax, .rsi);
        try x86.enc.ret(&w, a);
        try x86.enc.movReg64(&w, a, .rax, .rbx);
        try x86.enc.ret(&w, a);

        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }

    // 2. `test rdi, rdi; je L` proves `rdi == 0` at single-pred `L`, eliminating `xor edi, edi`.
    {
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.testReg64(&c, a, .rdi, .rdi);
        try x86.enc.jccRel32(&c, a, .e, 0);
        const j_end = c.items.len;
        try x86.enc.movReg64(&c, a, .rax, .rsi);
        try x86.enc.ret(&c, a);
        try image.patch(&c, j_end, @intCast(c.items.len));
        try x86.enc.xorReg32(&c, a, .rdi, .rdi);
        try x86.enc.movReg64(&c, a, .rax, .rdi);
        try x86.enc.ret(&c, a);

        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.testReg64(&w, a, .rdi, .rdi);
        try x86.enc.jccRel8(&w, a, .e, 4);
        try x86.enc.movReg64(&w, a, .rax, .rsi);
        try x86.enc.ret(&w, a);
        try x86.enc.movReg64(&w, a, .rax, .rdi);
        try x86.enc.ret(&w, a);

        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }

    // 3. `test rdi, rdi; jne L` proves `rdi == 0` on fallthrough, eliminating `xor edi, edi`.
    {
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.testReg64(&c, a, .rdi, .rdi);
        try x86.enc.jccRel32(&c, a, .ne, 0);
        const j_end = c.items.len;
        try x86.enc.xorReg32(&c, a, .rdi, .rdi);
        try x86.enc.movReg64(&c, a, .rax, .rdi);
        try x86.enc.ret(&c, a);
        try image.patch(&c, j_end, @intCast(c.items.len));
        try x86.enc.movReg64(&c, a, .rax, .rsi);
        try x86.enc.ret(&c, a);

        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.testReg64(&w, a, .rdi, .rdi);
        try x86.enc.jccRel8(&w, a, .ne, 4);
        try x86.enc.movReg64(&w, a, .rax, .rdi);
        try x86.enc.ret(&w, a);
        try x86.enc.movReg64(&w, a, .rax, .rsi);
        try x86.enc.ret(&w, a);

        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }

    // 4. Negative controls: `test edi, edi; je L` on non-zext32 `rdi` must keep `xor edi, edi`;
    //    multi-predecessor merge `L` (fallthrough + taken `jae`) must keep `xor ebx, ebx`.
    {
        var w32: ArrayListUnmanaged(u8) = .empty;
        defer w32.deinit(a);
        try x86.enc.testReg32(&w32, a, .rdi, .rdi);
        try x86.enc.jccRel8(&w32, a, .e, 4);
        try x86.enc.movReg64(&w32, a, .rax, .rsi);
        try x86.enc.ret(&w32, a);
        try x86.enc.xorReg32(&w32, a, .rdi, .rdi);
        try x86.enc.movReg64(&w32, a, .rax, .rdi);
        try x86.enc.ret(&w32, a);
        const before_w32 = try arena.allocator().dupe(u8, w32.items);
        try optimize(arena.allocator(), a, &w32, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_w32, w32.items);

        var merge: ArrayListUnmanaged(u8) = .empty;
        defer merge.deinit(a);
        try x86.enc.xorReg32(&merge, a, .rbx, .rbx);
        try x86.enc.cmpReg64(&merge, a, .rbx, .rsi);
        try x86.enc.jccRel8(&merge, a, .ae, 3);
        try x86.enc.movReg64(&merge, a, .rbx, .rsi);
        try x86.enc.xorReg32(&merge, a, .rbx, .rbx);
        try x86.enc.movReg64(&merge, a, .rax, .rbx);
        try x86.enc.ret(&merge, a);
        const before_m = try arena.allocator().dupe(u8, merge.items);
        try optimize(arena.allocator(), a, &merge, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_m, merge.items);

        // Live flags after redundant `xor` (`sete al`) must keep `xor`.
        var live_xor_flags: ArrayListUnmanaged(u8) = .empty;
        defer live_xor_flags.deinit(a);
        try x86.enc.xorReg32(&live_xor_flags, a, .rbx, .rbx);
        try x86.enc.cmpReg64(&live_xor_flags, a, .rdi, .rsi);
        try x86.enc.jccRel8(&live_xor_flags, a, .ae, 4);
        try x86.enc.movReg64(&live_xor_flags, a, .rax, .rsi);
        try x86.enc.ret(&live_xor_flags, a);
        try x86.enc.xorReg32(&live_xor_flags, a, .rbx, .rbx);
        try x86.enc.setccReg(&live_xor_flags, a, .e, .rax);
        try x86.enc.ret(&live_xor_flags, a);
        const before_lf = try arena.allocator().dupe(u8, live_xor_flags.items);
        try optimize(arena.allocator(), a, &live_xor_flags, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_lf, live_xor_flags.items);

        // Intervening flag clobber (`add rsi, 1`) between `test rdi, rdi` and `je` must block zero propagation.
        var clobber_flags: ArrayListUnmanaged(u8) = .empty;
        defer clobber_flags.deinit(a);
        try x86.enc.testReg64(&clobber_flags, a, .rdi, .rdi);
        try x86.enc.addImm64(&clobber_flags, a, .rsi, 1);
        try x86.enc.jccRel8(&clobber_flags, a, .e, 4);
        try x86.enc.movReg64(&clobber_flags, a, .rax, .rsi);
        try x86.enc.ret(&clobber_flags, a);
        try x86.enc.xorReg32(&clobber_flags, a, .rdi, .rdi);
        try x86.enc.movReg64(&clobber_flags, a, .rax, .rdi);
        try x86.enc.ret(&clobber_flags, a);
        const before_cf = try arena.allocator().dupe(u8, clobber_flags.items);
        try optimize(arena.allocator(), a, &clobber_flags, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_cf, clobber_flags.items);

        // Intervening tested-reg clobber (`mov rdi, rsi`) between `test rdi, rdi` and `je` must block propagation.
        var clobber_reg: ArrayListUnmanaged(u8) = .empty;
        defer clobber_reg.deinit(a);
        try x86.enc.testReg64(&clobber_reg, a, .rdi, .rdi);
        try x86.enc.movReg64(&clobber_reg, a, .rdi, .rsi);
        try x86.enc.jccRel8(&clobber_reg, a, .e, 4);
        try x86.enc.movReg64(&clobber_reg, a, .rax, .rsi);
        try x86.enc.ret(&clobber_reg, a);
        try x86.enc.xorReg32(&clobber_reg, a, .rdi, .rdi);
        try x86.enc.movReg64(&clobber_reg, a, .rax, .rdi);
        try x86.enc.ret(&clobber_reg, a);
        const before_cr = try arena.allocator().dupe(u8, clobber_reg.items);
        try optimize(arena.allocator(), a, &clobber_reg, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, before_cr, clobber_reg.items);
    }

    // 5. Forward `jmp` snapshot + consecutive target eliminations (exercises `pred_idx` transfer) +
    //    positive zero-extended `test r32` + `eq_mask` alias propagation across `je`.
    {
        // Forward `jmp` (preserved past `controlFlow` by `add rsi, 1`) to single-pred block with TWO
        // consecutive redundant writes (`xor ebx, ebx; xor ecx, ecx`), asserting exact redirected `jmp`.
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.xorReg32(&c, a, .rbx, .rbx);
        try x86.enc.xorReg32(&c, a, .rcx, .rcx);
        try x86.enc.cmpReg64(&c, a, .rdi, .rsi);
        try x86.enc.jccRel32(&c, a, .e, 0);
        const je_end = c.items.len;
        try x86.enc.addImm64(&c, a, .rsi, 1);
        try x86.enc.jmpRel32(&c, a, 0);
        const jmp_end = c.items.len;
        try image.patch(&c, je_end, @intCast(c.items.len));
        try x86.enc.movReg64(&c, a, .rax, .rsi);
        try x86.enc.ret(&c, a);
        try image.patch(&c, jmp_end, @intCast(c.items.len));
        try x86.enc.xorReg32(&c, a, .rbx, .rbx);
        try x86.enc.xorReg32(&c, a, .rcx, .rcx);
        try x86.enc.movReg64(&c, a, .rax, .rbx);
        try x86.enc.addReg64(&c, a, .rax, .rcx);
        try x86.enc.ret(&c, a);

        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.xorReg32(&w, a, .rbx, .rbx);
        try x86.enc.xorReg32(&w, a, .rcx, .rcx);
        try x86.enc.cmpReg64(&w, a, .rdi, .rsi);
        try x86.enc.jccRel8(&w, a, .e, 6);
        try x86.enc.addImm64(&w, a, .rsi, 1);
        try x86.enc.jmpRel8(&w, a, 4);
        try x86.enc.movReg64(&w, a, .rax, .rsi);
        try x86.enc.ret(&w, a);
        try x86.enc.leaIndexed64(&w, a, .rax, .rbx, .rcx, .x1, 0);
        try x86.enc.ret(&w, a);

        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);

        // Positive zero-extended `test edi, edi` (after `mov edi, esi`) + `eq_mask` alias `mov rdx, rdi`.
        var z32: ArrayListUnmanaged(u8) = .empty;
        defer z32.deinit(a);
        try x86.enc.movReg32(&z32, a, .rdi, .rsi);
        try x86.enc.movReg64(&z32, a, .rdx, .rdi);
        try x86.enc.testReg32(&z32, a, .rdi, .rdi);
        try x86.enc.jccRel32(&z32, a, .e, 0);
        const jz_end = z32.items.len;
        try x86.enc.movReg64(&z32, a, .rax, .rsi);
        try x86.enc.ret(&z32, a);
        try image.patch(&z32, jz_end, @intCast(z32.items.len));
        try x86.enc.xorReg32(&z32, a, .rdx, .rdx);
        try x86.enc.movReg64(&z32, a, .rax, .rdx);
        try x86.enc.ret(&z32, a);

        try optimize(arena.allocator(), a, &z32, .{}, .strict, .{ .win = false });
        try testing.expectEqual(@as(usize, 0), mem.count(u8, z32.items, "\x31\xd2"));
    }
}

test "x86 peephole deadMovePass retargets general plain GPR loads and identity extensions" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Positive: 64-bit pointer-chase load (`mov r8, [rcx+16]; mov rcx, r8; mov rax, rcx; ret`), 32-bit load with REX
    //    insert (`mov ecx, [rdi+4]; mov r8, rcx; mov rax, r8; ret`), chained `movzbl` with REX removal + identity `movzx8` + `mov64`
    //    (`movzbl r8d, [rdi]; movzbl r9d, r8b; mov rax, r9; ret`), `movzwl + movsxd`, `movsbl + movsxd`, `movswl +
    //    movsxd`, `movsxd + mov64`, and CFG-dead across branch.
    {
        // Pointer chase: `mov r8, [rdi+16]; mov rdi, r8; mov rax, rdi; ret` -> `mov rdi, [rdi+16]; mov rax, rdi; ret`
        // (and deadMovePass keeps `rdi` live via `mov rax, rdi`, then folds into `mov rax, [rdi+16]; ret`!).
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadBase64(&c, a, .r8, .rdi, 16);
        try x86.enc.movReg64(&c, a, .rdi, .r8);
        try x86.enc.movReg64(&c, a, .rax, .rdi);
        try x86.enc.ret(&c, a);
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.loadBase64(&w, a, .rax, .rdi, 16);
        try x86.enc.ret(&w, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }
    {
        // Pointer chase where `rdi` itself is preserved for return in `rdx`: `mov r8, [rdi]; mov rdi, r8; mov rdx, rdi;
        // add rax, rdi; ret` -> `mov rdi, [rdi]; mov rdx, rdi; add rax, rdi; ret` (verifies `new_dst == base`
        // retarget).
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadBase64(&c, a, .r8, .rdi, 0);
        try x86.enc.movReg64(&c, a, .rdi, .r8);
        try x86.enc.movReg64(&c, a, .rdx, .rdi);
        try x86.enc.addReg64(&c, a, .rax, .rdi);
        try x86.enc.ret(&c, a);
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.loadBase64(&w, a, .rdi, .rdi, 0);
        try x86.enc.movReg64(&w, a, .rdx, .rdi);
        try x86.enc.addReg64(&w, a, .rax, .rdi);
        try x86.enc.ret(&w, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }
    {
        // 32-bit load REX insert (`mov ecx, [rdi+4]; mov r8, rcx; mov rdx, r8; add rax, r8; ret` -> `mov r8d, [rdi+4];
        // ...`).
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadBase32(&c, a, .rcx, .rdi, 4);
        try x86.enc.movReg64(&c, a, .r8, .rcx);
        try x86.enc.movReg64(&c, a, .rdx, .r8);
        try x86.enc.addReg64(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.loadBase32(&w, a, .r8, .rdi, 4);
        try x86.enc.movReg64(&w, a, .rdx, .r8);
        try x86.enc.addReg64(&w, a, .rax, .r8);
        try x86.enc.ret(&w, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }
    {
        // Chained `movzbl` with REX removal: `movzbl r8d, [rdi]; movzbl r9d, r8b; mov rax, r9; ret` -> `movzbl eax,
        // [rdi]; ret`.
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadBase8Z(&c, a, .r8, .rdi, 0);
        try x86.enc.movzx8(&c, a, .r9, .r8);
        try x86.enc.movReg64(&c, a, .rax, .r9);
        try x86.enc.ret(&c, a);
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.loadBase8Z(&w, a, .rax, .rdi, 0);
        try x86.enc.ret(&w, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }
    {
        // Extending loads + identity extensions: `movzbl + movsx16`, `movzwl`, `movsbl`, `movswl`, `movsxd`.
        const ext_cases = [_]struct { load: RetargetLoadKind, ext: RegExtendKind }{
            .{ .load = .movzx8, .ext = .movsx16 },
            .{ .load = .movzx16, .ext = .movsxd },
            .{ .load = .movsx8, .ext = .movsxd },
            .{ .load = .movsx16, .ext = .movsxd },
            .{ .load = .movsxd, .ext = .movsxd },
        };
        for (ext_cases) |tc| {
            var c: ArrayListUnmanaged(u8) = .empty;
            defer c.deinit(a);
            var w: ArrayListUnmanaged(u8) = .empty;
            defer w.deinit(a);
            switch (tc.load) {
                .movzx8 => {
                    try x86.enc.loadBase8Z(&c, a, .r8, .rdi, 8);
                    try x86.enc.loadBase8Z(&w, a, .rax, .rdi, 8);
                },
                .movzx16 => {
                    try x86.enc.loadBase16(&c, a, .r8, .rdi, 8);
                    try x86.enc.loadBase16(&w, a, .rax, .rdi, 8);
                },
                .movsx8 => {
                    try x86.enc.loadSextBase8(&c, a, .r8, .rdi, 8);
                    try x86.enc.loadSextBase8(&w, a, .rax, .rdi, 8);
                },
                .movsx16 => {
                    try x86.enc.loadSextBase16(&c, a, .r8, .rdi, 8);
                    try x86.enc.loadSextBase16(&w, a, .rax, .rdi, 8);
                },
                .movsxd => {
                    try x86.enc.loadSextBase32(&c, a, .r8, .rdi, 8);
                    try x86.enc.loadSextBase32(&w, a, .rax, .rdi, 8);
                },
                else => unreachable,
            }
            switch (tc.ext) {
                .movsx16 => try x86.enc.movsx16(&c, a, .rax, .r8),
                .movsxd => try x86.enc.movsxd(&c, a, .rax, .r8),
                else => unreachable,
            }
            try x86.enc.ret(&c, a);
            try x86.enc.ret(&w, a);
            try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
            try testing.expectEqualSlices(u8, w.items, c.items);
        }
    }
    {
        // Index aliasing (`new_dst == index`): `mov r8, [rdi + rsi*4]; mov rsi, r8; mov rdx, rsi; add rax, rsi; ret`
        // -> `mov rsi, [rdi + rsi*4]; ...` (address computation precedes write to `rsi`).
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadIndexed64(&c, a, .r8, .rdi, .rsi, .x4, 0);
        try x86.enc.movReg64(&c, a, .rsi, .r8);
        try x86.enc.movReg64(&c, a, .rdx, .rsi);
        try x86.enc.addReg64(&c, a, .rax, .rsi);
        try x86.enc.ret(&c, a);
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.loadIndexed64(&w, a, .rsi, .rdi, .rsi, .x4, 0);
        try x86.enc.movReg64(&w, a, .rdx, .rsi);
        try x86.enc.addReg64(&w, a, .rax, .rsi);
        try x86.enc.ret(&w, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }
    {
        // `isFullWriteGpr` recognizes extending loads (`movsx8`/`movzwl`) as full 64-bit kills of `r8`.
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.movReg64(&c, a, .r8, .rsi);
        try x86.enc.loadSextBase8(&c, a, .r8, .rdi, 0);
        try x86.enc.movReg64(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.loadSextBase8(&w, a, .rax, .rdi, 0);
        try x86.enc.ret(&w, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }

    {
        // Indexed SIB + disp32 addressing + CFG-dead across branch: `mov r8, [r12 + r13*8 + 0x120]; mov r9, r8; test
        // rsi, rsi; je L1; mov r8, 1; mov rax, r9; ret; L1: mov r8, 2; mov rax, r9; ret` -> `mov r9, [r12 + r13*8 + 0x120];
        // ...` (REX.X/B, SIB, disp32 preserved).
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadIndexed64(&c, a, .r8, .r12, .r13, .x8, 0x120);
        try x86.enc.movReg64(&c, a, .r9, .r8);
        try x86.enc.testReg64(&c, a, .rsi, .rsi);
        try x86.enc.jccRel32(&c, a, .e, 0);
        const je_l1 = c.items.len;
        try x86.enc.movImm64(&c, a, .r8, 1);
        try x86.enc.movReg64(&c, a, .rax, .r9);
        try x86.enc.addReg64(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);
        try image.patch(&c, je_l1, @intCast(c.items.len));
        try x86.enc.movImm64(&c, a, .r8, 2);
        try x86.enc.movReg64(&c, a, .rax, .r9);
        try x86.enc.addReg64(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);

        var want_load: ArrayListUnmanaged(u8) = .empty;
        defer want_load.deinit(a);
        try x86.enc.loadIndexed64(&want_load, a, .r9, .r12, .r13, .x8, 0x120);

        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, want_load.items, c.items[0..want_load.items.len]);
        try testing.expectEqual(@as(usize, 0), mem.count(u8, c.items, "\x4d\x89\xc1")); // mov r9, r8 eliminated
    }
    {
        // Redundant self-move / self-extend after zero-extending byte load.
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadBase8Z(&c, a, .rax, .rdi, 0);
        try x86.enc.movzx8(&c, a, .rax, .rax);
        try x86.enc.movReg32(&c, a, .rax, .rax);
        try x86.enc.ret(&c, a);
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.loadBase8Z(&w, a, .rax, .rdi, 0);
        try x86.enc.ret(&w, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }

    // 2. Negative controls: live temp, 64-bit load + 32-bit truncating move, 64-bit load + `movzx8`,
    //    `movzx8` + `movsx8` (sign bit differs), Win64 callee-saved `rdi`, and branch target on move.
    {
        // Live temp `r8` used after `mov rax, r8` -> must NOT fold (`mov r8, [rdi]` stays).
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadBase64(&c, a, .r8, .rdi, 0);
        try x86.enc.movReg64(&c, a, .rax, .r8);
        try x86.enc.movReg64(&c, a, .rdx, .r8);
        try x86.enc.ret(&c, a);
        const orig = try a.dupe(u8, c.items);
        defer a.free(orig);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig, c.items);
    }
    {
        // 64-bit load + 32-bit move (`mov r8, [rdi]; mov eax, r8d; ret`) truncates upper 32 bits -> must NOT fold.
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadBase64(&c, a, .r8, .rdi, 0);
        try x86.enc.movReg32(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);
        const orig = try a.dupe(u8, c.items);
        defer a.free(orig);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig, c.items);
    }
    {
        // `movzbl r8d, [rdi]; movsx rax, r8b; ret` changes sign of values >= 128 -> must NOT fold.
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadBase8Z(&c, a, .r8, .rdi, 0);
        try x86.enc.movsx8(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);
        const orig = try a.dupe(u8, c.items);
        defer a.free(orig);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig, c.items);
    }
    {
        // Win64 callee-saved `rdi` live at `ret` -> must NOT fold when `.win = true`.
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadBase64(&c, a, .rdi, .rcx, 0);
        try x86.enc.movReg64(&c, a, .rax, .rdi);
        try x86.enc.ret(&c, a);
        const orig = try a.dupe(u8, c.items);
        defer a.free(orig);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = true });
        try testing.expectEqualSlices(u8, orig, c.items);
    }
    {
        // Branch target landing on `mov rax, r8` -> must NOT fold.
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.cmpReg64(&c, a, .rsi, .rdx);
        try x86.enc.jccRel32(&c, a, .e, 0);
        const je_mov = c.items.len;
        try x86.enc.loadBase64(&c, a, .r8, .rdi, 0);
        try image.patch(&c, je_mov, @intCast(c.items.len));
        try x86.enc.movReg64(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqual(@as(usize, 1), mem.count(u8, c.items, "\x4c\x89\xc0")); // mov rax, r8 preserved
    }
    {
        // 64-bit load + `movzx8` truncates upper 56 bits -> must NOT fold.
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadBase64(&c, a, .r8, .rdi, 0);
        try x86.enc.movzx8(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);
        const orig = try a.dupe(u8, c.items);
        defer a.free(orig);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig, c.items);
    }
    {
        // Signed load (`movsx8` / `movsxd`) + 32-bit truncating move clears upper 32 bits -> must NOT fold.
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadSextBase8(&c, a, .r8, .rdi, 0);
        try x86.enc.movReg32(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);
        const orig = try a.dupe(u8, c.items);
        defer a.free(orig);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig, c.items);
    }
    {
        // Temp `r8` live on only one CFG successor -> must NOT fold.
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadBase64(&c, a, .r8, .rdi, 0);
        try x86.enc.movReg64(&c, a, .r9, .r8);
        try x86.enc.testReg64(&c, a, .rsi, .rsi);
        try x86.enc.jccRel32(&c, a, .e, 0);
        const je_l1 = c.items.len;
        try x86.enc.movImm64(&c, a, .r8, 1);
        try x86.enc.movReg64(&c, a, .rax, .r9);
        try x86.enc.ret(&c, a);
        try image.patch(&c, je_l1, @intCast(c.items.len));
        try x86.enc.movReg64(&c, a, .rax, .r9);
        try x86.enc.addReg64(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqual(@as(usize, 1), mem.count(u8, c.items, "\x4d\x89\xc1")); // mov r9, r8 preserved
    }
}

test "x86 peephole retargets non-RIP lea, forwards dead-RHS ALU moves, and folds swapped shl+add" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Non-RIP `lea` retargeting: 64-bit indexed SIB chain, base/index aliasing, 64-bit `[rsp+disp]`,
    //    32-bit `lea` REX insert (`ecx` -> `r8d`) and REX drop (`r8d` -> `eax`), plus negative controls.
    {
        // `lea rcx, [rdi + r12 + 0x10]; mov r9, rcx; mov rax, r9; ret` -> `lea rax, [rdi + r12 + 0x10]; ret`
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.leaIndexed64(&c, a, .rcx, .rdi, .r12, .x1, 0x10);
        try x86.enc.movReg64(&c, a, .r9, .rcx);
        try x86.enc.movReg64(&c, a, .rax, .r9);
        try x86.enc.ret(&c, a);
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.leaIndexed64(&w, a, .rax, .rdi, .r12, .x1, 0x10);
        try x86.enc.ret(&w, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }
    {
        // Base/index aliasing (`new_dst == base` and `new_dst == index`): `lea r8, [rdi + rsi*4 + 8]; mov rsi, r8; mov
        // rdx, rsi; add rax, rsi; ret` -> `lea rsi, [rdi + rsi*4 + 8]; ...`
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.leaIndexed64(&c, a, .r8, .rdi, .rsi, .x4, 8);
        try x86.enc.movReg64(&c, a, .rsi, .r8);
        try x86.enc.movReg64(&c, a, .rdx, .rsi);
        try x86.enc.addReg64(&c, a, .rax, .rsi);
        try x86.enc.ret(&c, a);
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.leaIndexed64(&w, a, .rsi, .rdi, .rsi, .x4, 8);
        try x86.enc.movReg64(&w, a, .rdx, .rsi);
        try x86.enc.addReg64(&w, a, .rax, .rsi);
        try x86.enc.ret(&w, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }
    {
        // `lea r8, [rsp + 0x20]; mov rax, r8; ret` -> `lea rax, [rsp + 0x20]; ret`
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.leaBase64(&c, a, .r8, .rsp, 0x20);
        try x86.enc.movReg64(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.leaBase64(&w, a, .rax, .rsp, 0x20);
        try x86.enc.ret(&w, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }
    {
        // 32-bit `lea` REX insert (`ecx` -> `r8d`) and REX drop (`r8d` -> `eax`).
        var c_ins: ArrayListUnmanaged(u8) = .empty;
        defer c_ins.deinit(a);
        try x86.enc.leaBase32(&c_ins, a, .rcx, .rdi, 8);
        try x86.enc.movReg64(&c_ins, a, .r8, .rcx);
        try x86.enc.movReg64(&c_ins, a, .rdx, .r8);
        try x86.enc.addReg64(&c_ins, a, .rax, .r8);
        try x86.enc.ret(&c_ins, a);
        var w_ins: ArrayListUnmanaged(u8) = .empty;
        defer w_ins.deinit(a);
        try x86.enc.leaBase32(&w_ins, a, .r8, .rdi, 8);
        try x86.enc.movReg64(&w_ins, a, .rdx, .r8);
        try x86.enc.addReg64(&w_ins, a, .rax, .r8);
        try x86.enc.ret(&w_ins, a);
        try optimize(arena.allocator(), a, &c_ins, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w_ins.items, c_ins.items);

        var c_drop: ArrayListUnmanaged(u8) = .empty;
        defer c_drop.deinit(a);
        try x86.enc.leaBase32(&c_drop, a, .r8, .rdi, 8);
        try x86.enc.movReg32(&c_drop, a, .rax, .r8);
        try x86.enc.ret(&c_drop, a);
        var w_drop: ArrayListUnmanaged(u8) = .empty;
        defer w_drop.deinit(a);
        try x86.enc.leaBase32(&w_drop, a, .rax, .rdi, 8);
        try x86.enc.ret(&w_drop, a);
        try optimize(arena.allocator(), a, &c_drop, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w_drop.items, c_drop.items);
    }
    {
        // Negative: 64-bit `lea` + 32-bit truncating move (`lea r8, [rdi + 8]; mov eax, r8d; ret`) must NOT fold.
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.leaBase64(&c, a, .r8, .rdi, 8);
        try x86.enc.movReg32(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);
        const orig = try a.dupe(u8, c.items);
        defer a.free(orig);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig, c.items);
    }

    // 2. Dead-RHS move forwarding into reg-reg ALU (`mov tmp, src; add/sub/xor/or/and dst, tmp` -> `op dst, src`).
    {
        // `mov rdi, rax; xor r12, rdi; je ...` -> `xor r12, rax; je ...` (preserving flags).
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.movReg64(&c, a, .rdi, .rax);
        try x86.enc.xorReg64(&c, a, .r12, .rdi);
        try x86.enc.jccRel32(&c, a, .e, 0);
        const je_end = c.items.len;
        try x86.enc.movReg64(&c, a, .rax, .r12);
        try x86.enc.ret(&c, a);
        try image.patch(&c, je_end, @intCast(c.items.len));
        try x86.enc.movImm64(&c, a, .rax, 1);
        try x86.enc.ret(&c, a);

        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0x49, 0x31, 0xc4 }, c.items[0..3]); // xor r12, rax
        try testing.expectEqual(@as(usize, 0), mem.count(u8, c.items, "\x48\x89\xc7")); // mov rdi, rax gone
    }
    {
        // `add`, `or`, `and`, plus self-alias `m1.src == alu.lhs` (`mov r8, rax; and rax, r8; ret` -> `and rax, rax;
        // ret`).
        for ([_]u8{ 0x01, 0x09, 0x21 }) |op_rr| {
            var c: ArrayListUnmanaged(u8) = .empty;
            defer c.deinit(a);
            try x86.enc.movReg64(&c, a, .r8, .rsi);
            try c.appendSlice(a, &.{ 0x4c, op_rr, 0xc0 }); // op rax, r8
            try x86.enc.ret(&c, a);
            try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
            try testing.expectEqualSlices(u8, &.{ 0x48, op_rr, 0xf0, 0xc3 }, c.items); // op rax, rsi; ret
        }
        var c_self: ArrayListUnmanaged(u8) = .empty;
        defer c_self.deinit(a);
        try x86.enc.movReg64(&c_self, a, .r8, .rax);
        try x86.enc.andReg64(&c_self, a, .rax, .r8);
        try x86.enc.ret(&c_self, a);
        var w_self: ArrayListUnmanaged(u8) = .empty;
        defer w_self.deinit(a);
        try x86.enc.andReg64(&w_self, a, .rax, .rax);
        try x86.enc.ret(&w_self, a);
        try optimize(arena.allocator(), a, &c_self, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w_self.items, c_self.items);
    }
    {
        // 32-bit dead-RHS forward: `mov r8d, esi; sub eax, r8d; ret` -> `sub eax, esi; ret` (drops REX).
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.movReg32(&c, a, .r8, .rsi);
        try x86.enc.subReg32(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.subReg32(&w, a, .rax, .rsi);
        try x86.enc.ret(&w, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }
    {
        // Negatives: 32-bit `mov` + 64-bit `xor`, Win64 callee-saved `rdi`, and `r8` live on one CFG arm.
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.movReg32(&c, a, .r8, .rsi);
        try x86.enc.xorReg64(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);
        const orig = try a.dupe(u8, c.items);
        defer a.free(orig);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig, c.items);

        var c_win: ArrayListUnmanaged(u8) = .empty;
        defer c_win.deinit(a);
        try x86.enc.movReg64(&c_win, a, .rdi, .rsi);
        try x86.enc.xorReg64(&c_win, a, .rax, .rdi);
        try x86.enc.ret(&c_win, a);
        const orig_win = try a.dupe(u8, c_win.items);
        defer a.free(orig_win);
        try optimize(arena.allocator(), a, &c_win, .{}, .strict, .{ .win = true });
        try testing.expectEqualSlices(u8, orig_win, c_win.items);

        var c_cfg: ArrayListUnmanaged(u8) = .empty;
        defer c_cfg.deinit(a);
        try x86.enc.movReg64(&c_cfg, a, .r8, .rsi);
        try x86.enc.xorReg64(&c_cfg, a, .rax, .r8);
        try x86.enc.jccRel32(&c_cfg, a, .e, 0);
        const je_live = c_cfg.items.len;
        try x86.enc.movImm64(&c_cfg, a, .r8, 0);
        try x86.enc.ret(&c_cfg, a);
        try image.patch(&c_cfg, je_live, @intCast(c_cfg.items.len));
        try x86.enc.movReg64(&c_cfg, a, .rdx, .r8);
        try x86.enc.ret(&c_cfg, a);
        try optimize(arena.allocator(), a, &c_cfg, .{}, .strict, .{ .win = false });
        try testing.expectEqual(@as(usize, 1), mem.count(u8, c_cfg.items, "\x49\x89\xf0")); // mov r8, rsi kept
    }

    // 3. Swapped `shl tmp, 1|2|3; add dst, tmp` -> `lea dst, [dst + tmp*(1<<k)]` when `tmp` and flags die.
    {
        // 64-bit shift-by-3 and shift-by-1: `shl rdi, k; add rax, rdi; ret` -> `lea rax, [rax + rdi*(1<<k)]; ret`
        for ([_]struct { k: u8, sc: x86.enc.Scale }{ .{ .k = 1, .sc = .x2 }, .{ .k = 3, .sc = .x8 } }) |tc| {
            var c: ArrayListUnmanaged(u8) = .empty;
            defer c.deinit(a);
            try x86.enc.shlImm64(&c, a, .rdi, tc.k);
            try x86.enc.addReg64(&c, a, .rax, .rdi);
            try x86.enc.ret(&c, a);
            var w: ArrayListUnmanaged(u8) = .empty;
            defer w.deinit(a);
            try x86.enc.leaIndexed64(&w, a, .rax, .rax, .rdi, tc.sc, 0);
            try x86.enc.ret(&w, a);
            try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
            try testing.expectEqualSlices(u8, w.items, c.items);
        }
    }
    {
        // 32-bit: `shl r8d, 2; add eax, r8d; ret` -> `lea eax, [rax + r8*4]; ret`
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.shlImm32(&c, a, .r8, 2);
        try x86.enc.addReg32(&c, a, .rax, .r8);
        try x86.enc.ret(&c, a);
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.leaIndexed32(&w, a, .rax, .rax, .r8, .x4, 0);
        try x86.enc.ret(&w, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, w.items, c.items);
    }
    {
        // Negatives: live `tmp` (`shl rdi, 3; add rax, rdi; mov rdx, rdi; ret`), Win64 callee-saved `rdi`,
        // and live flags (`je`) MUST NOT fold.
        var c_live: ArrayListUnmanaged(u8) = .empty;
        defer c_live.deinit(a);
        try x86.enc.shlImm64(&c_live, a, .rdi, 3);
        try x86.enc.addReg64(&c_live, a, .rax, .rdi);
        try x86.enc.movReg64(&c_live, a, .rdx, .rdi);
        try x86.enc.ret(&c_live, a);
        const orig_live = try a.dupe(u8, c_live.items);
        defer a.free(orig_live);
        try optimize(arena.allocator(), a, &c_live, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_live, c_live.items);

        var c_win: ArrayListUnmanaged(u8) = .empty;
        defer c_win.deinit(a);
        try x86.enc.shlImm64(&c_win, a, .rdi, 3);
        try x86.enc.addReg64(&c_win, a, .rax, .rdi);
        try x86.enc.ret(&c_win, a);
        const orig_win = try a.dupe(u8, c_win.items);
        defer a.free(orig_win);
        try optimize(arena.allocator(), a, &c_win, .{}, .strict, .{ .win = true });
        try testing.expectEqualSlices(u8, orig_win, c_win.items);

        var c_flags: ArrayListUnmanaged(u8) = .empty;
        defer c_flags.deinit(a);
        try x86.enc.shlImm64(&c_flags, a, .rdi, 3);
        try x86.enc.addReg64(&c_flags, a, .rax, .rdi);
        try x86.enc.jccRel8(&c_flags, a, .e, 1);
        try x86.enc.ret(&c_flags, a);
        try x86.enc.ret(&c_flags, a);
        const orig_flags = try a.dupe(u8, c_flags.items);
        defer a.free(orig_flags);
        try optimize(arena.allocator(), a, &c_flags, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_flags, c_flags.items);
    }
}

test "foldByteExtractPass folds high-byte and shift-24 byte extracts and retargets mid-byte shifts" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. 3-insn high-byte extract: `mov rdi, rcx; shr rdi, 8; movzx eax, dil; ret` -> `movzx eax, ch; ret`.
    {
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.movReg64(&c, a, .rdi, .rcx);
        try x86.enc.shrImm64(&c, a, .rdi, 8);
        try x86.enc.movzx8(&c, a, .rax, .rdi);
        try x86.enc.ret(&c, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0x0f, 0xb6, 0xc5, 0xc3 }, c.items);
    }
    // 2. 2-insn high-byte extract: `shr rbx, 8; movzx eax, bl; ret` -> `movzx eax, bh; ret` (when rbx dead? use rdx!).
    {
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.shrImm64(&c, a, .rdx, 8);
        try x86.enc.movzx8(&c, a, .rax, .rdx);
        try x86.enc.xorReg32(&c, a, .rdx, .rdx);
        try x86.enc.ret(&c, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0x0f, 0xb6, 0xc6, 0x31, 0xd2, 0xc3 }, c.items);
    }
    // 3. `shr 24 + movzx`: 3-insn (`mov rdi, rcx; shr rdi, 24; movzx eax, dil`) -> `mov eax, ecx; shr eax, 24`,
    //    and 2-insn same-reg (`shr rax, 24; movzx eax, al`) -> `shr eax, 24`.
    {
        var c3: ArrayListUnmanaged(u8) = .empty;
        defer c3.deinit(a);
        try x86.enc.movReg64(&c3, a, .rdi, .rcx);
        try x86.enc.shrImm64(&c3, a, .rdi, 24);
        try x86.enc.movzx8(&c3, a, .rax, .rdi);
        try x86.enc.ret(&c3, a);
        try optimize(arena.allocator(), a, &c3, .{}, .strict, .{ .win = false });
        var w3: ArrayListUnmanaged(u8) = .empty;
        defer w3.deinit(a);
        try x86.enc.movReg32(&w3, a, .rax, .rcx);
        try x86.enc.shrImm32(&w3, a, .rax, 24);
        try x86.enc.ret(&w3, a);
        try testing.expectEqualSlices(u8, w3.items, c3.items);

        var c2: ArrayListUnmanaged(u8) = .empty;
        defer c2.deinit(a);
        try x86.enc.shrImm64(&c2, a, .rax, 24);
        try x86.enc.movzx8(&c2, a, .rax, .rax);
        try x86.enc.ret(&c2, a);
        try optimize(arena.allocator(), a, &c2, .{}, .strict, .{ .win = false });
        var w2: ArrayListUnmanaged(u8) = .empty;
        defer w2.deinit(a);
        try x86.enc.shrImm32(&w2, a, .rax, 24);
        try x86.enc.ret(&w2, a);
        try testing.expectEqualSlices(u8, w2.items, c2.items);
    }
    // 4. Mid-byte extract (`shr 16`): `mov rdi, rcx; shr rdi, 16; movzx eax, dil` -> `mov eax, ecx; shr eax, 16; movzx
    //    eax, al`.
    {
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.movReg64(&c, a, .rdi, .rcx);
        try x86.enc.shrImm64(&c, a, .rdi, 16);
        try x86.enc.movzx8(&c, a, .rax, .rdi);
        try x86.enc.ret(&c, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        var w: ArrayListUnmanaged(u8) = .empty;
        defer w.deinit(a);
        try x86.enc.movReg32(&w, a, .rax, .rcx);
        try x86.enc.shrImm32(&w, a, .rax, 16);
        try x86.enc.movzx8(&w, a, .rax, .rax);
        try x86.enc.ret(&w, a);
        try testing.expectEqualSlices(u8, w.items, c.items);
    }
    // 5. Negative controls: live `tmp`, live flags (`je`), high-8-bit ineligible dst (`r8`) / src (`rsi`), `imm == 32`.
    {
        // Live `tmp` (`rdx` returned alongside `rax`).
        var c_live: ArrayListUnmanaged(u8) = .empty;
        defer c_live.deinit(a);
        try x86.enc.movReg64(&c_live, a, .rdx, .rcx);
        try x86.enc.shrImm64(&c_live, a, .rdx, 8);
        try x86.enc.movzx8(&c_live, a, .rax, .rdx);
        try x86.enc.ret(&c_live, a);
        const orig_live = try a.dupe(u8, c_live.items);
        defer a.free(orig_live);
        try optimize(arena.allocator(), a, &c_live, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_live, c_live.items);

        // Live flags after `shr` (`movzx` preserves flags, `je` reads ZF from `shr`).
        var c_flags: ArrayListUnmanaged(u8) = .empty;
        defer c_flags.deinit(a);
        try x86.enc.movReg64(&c_flags, a, .rdi, .rcx);
        try x86.enc.shrImm64(&c_flags, a, .rdi, 8);
        try x86.enc.movzx8(&c_flags, a, .rax, .rdi);
        try x86.enc.jccRel8(&c_flags, a, .e, 1);
        try x86.enc.ret(&c_flags, a);
        try x86.enc.ret(&c_flags, a);
        const orig_flags = try a.dupe(u8, c_flags.items);
        defer a.free(orig_flags);
        try optimize(arena.allocator(), a, &c_flags, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_flags, c_flags.items);

        // `imm == 32` reads upper 32 bits of 64-bit `rcx`, so it MUST NOT narrow to 32-bit.
        var c_32: ArrayListUnmanaged(u8) = .empty;
        defer c_32.deinit(a);
        try x86.enc.movReg64(&c_32, a, .rdi, .rcx);
        try x86.enc.shrImm64(&c_32, a, .rdi, 32);
        try x86.enc.movzx8(&c_32, a, .rax, .rdi);
        try x86.enc.ret(&c_32, a);
        const orig_32 = try a.dupe(u8, c_32.items);
        defer a.free(orig_32);
        try optimize(arena.allocator(), a, &c_32, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_32, c_32.items);

        // `dst = r8` cannot encode `movzx r8d, ch` (REX forbids high-8-bit subreg), so 64-bit input narrows to 32-bit
        // retarget (11B -> 11B, freeing `rdi`), while already-32-bit `mov ecx, edi; shr ecx, 16; movzx r8d, cl` (9B)
        // stays intact so encoded size never grows.
        var c_r8_live: ArrayListUnmanaged(u8) = .empty;
        defer c_r8_live.deinit(a);
        try x86.enc.movReg64(&c_r8_live, a, .rdi, .rcx);
        try x86.enc.shrImm64(&c_r8_live, a, .rdi, 8);
        try x86.enc.movzx8(&c_r8_live, a, .r8, .rdi);
        try x86.enc.addReg64(&c_r8_live, a, .rax, .r8);
        try x86.enc.movReg64(&c_r8_live, a, .rdx, .r8);
        try x86.enc.ret(&c_r8_live, a);
        try optimize(arena.allocator(), a, &c_r8_live, .{}, .strict, .{ .win = false });
        var w_r8: ArrayListUnmanaged(u8) = .empty;
        defer w_r8.deinit(a);
        try x86.enc.movReg32(&w_r8, a, .r8, .rcx);
        try x86.enc.shrImm32(&w_r8, a, .r8, 8);
        try x86.enc.movzx8(&w_r8, a, .r8, .r8);
        try x86.enc.addReg64(&w_r8, a, .rax, .r8);
        try x86.enc.movReg64(&w_r8, a, .rdx, .r8);
        try x86.enc.ret(&w_r8, a);
        try testing.expectEqualSlices(u8, w_r8.items, c_r8_live.items);

        var c_grow: ArrayListUnmanaged(u8) = .empty;
        defer c_grow.deinit(a);
        try x86.enc.movReg32(&c_grow, a, .rcx, .rdi);
        try x86.enc.shrImm32(&c_grow, a, .rcx, 16);
        try x86.enc.movzx8(&c_grow, a, .r8, .rcx);
        try x86.enc.addReg64(&c_grow, a, .rax, .r8);
        try x86.enc.movReg64(&c_grow, a, .rdx, .r8);
        try x86.enc.ret(&c_grow, a);
        const orig_grow = try a.dupe(u8, c_grow.items);
        defer a.free(orig_grow);
        try optimize(arena.allocator(), a, &c_grow, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_grow, c_grow.items);
    }
}

test "rmwMemAluPass folds dead-temp load+alu+store into memory-destination ALU and preserves flags" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. 64-bit Rc::drop pattern: `mov rsi, [rdi+8]; sub rsi, 1; mov [rdi+8], rsi; test rsi, rsi; jne +1; ret; ret` `redundantTestPass`
    //    kills `test rsi, rsi`, then `rmwMemAluPass` folds into `sub qword ptr [rdi+8], 1; jne ...`.
    {
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadBase64(&c, a, .rsi, .rdi, 8);
        try x86.enc.subImm64(&c, a, .rsi, 1);
        try x86.enc.storeBase64(&c, a, .rsi, .rdi, 8);
        try x86.enc.testReg64(&c, a, .rsi, .rsi);
        try x86.enc.jccRel8(&c, a, .ne, 1);
        try x86.enc.ret(&c, a);
        try x86.enc.ret(&c, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        // `48 83 6f 08 01` = `sub qword ptr [rdi+8], 1`, `75 01` = `jne +1`, `c3 c3`
        try testing.expectEqualSlices(u8, &.{ 0x48, 0x83, 0x6f, 0x08, 0x01, 0x75, 0x01, 0xc3, 0xc3 }, c.items);
    }
    // 2. 64-bit imm32 on SIB addressing with high registers: `mov r9, [r8+r10*8+16]; add r9, 0x1000; mov [r8+r10*8+16],
    //    r9; ret`.
    {
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.loadIndexed64(&c, a, .r9, .r8, .r10, .x8, 16);
        try x86.enc.addImm64(&c, a, .r9, 0x1000);
        try x86.enc.storeIndexed64(&c, a, .r9, .r8, .r10, .x8, 16);
        try x86.enc.ret(&c, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        // `4b 81 44 d0 10 00 10 00 00` = `add qword ptr [r8+r10*8+16], 0x1000`
        try testing.expectEqualSlices(u8, &.{ 0x4b, 0x81, 0x44, 0xd0, 0x10, 0x00, 0x10, 0x00, 0x00, 0xc3 }, c.items);
    }
    // 3. 32-bit immediate and 64-bit register-source RMW (`xor [rdi], r9` and `and dword ptr [rdi+4], 0x7f`).
    {
        var c_reg: ArrayListUnmanaged(u8) = .empty;
        defer c_reg.deinit(a);
        try x86.enc.loadBase64(&c_reg, a, .rsi, .rdi, 0);
        try x86.enc.xorReg64(&c_reg, a, .rsi, .r9);
        try x86.enc.storeBase64(&c_reg, a, .rsi, .rdi, 0);
        try x86.enc.ret(&c_reg, a);
        try optimize(arena.allocator(), a, &c_reg, .{}, .strict, .{ .win = false });
        // `4c 31 0f` = `xor qword ptr [rdi], r9`
        try testing.expectEqualSlices(u8, &.{ 0x4c, 0x31, 0x0f, 0xc3 }, c_reg.items);

        var c_32: ArrayListUnmanaged(u8) = .empty;
        defer c_32.deinit(a);
        try x86.enc.loadBase32(&c_32, a, .rsi, .rdi, 4);
        try x86.enc.andImm32(&c_32, a, .rsi, 0x7f);
        try x86.enc.storeBase32(&c_32, a, .rsi, .rdi, 4);
        try x86.enc.ret(&c_32, a);
        try optimize(arena.allocator(), a, &c_32, .{}, .strict, .{ .win = false });
        // `83 67 04 7f` = `and dword ptr [rdi+4], 0x7f`
        try testing.expectEqualSlices(u8, &.{ 0x83, 0x67, 0x04, 0x7f, 0xc3 }, c_32.items);
    }
    // 4. Negative controls: live temp (`rax` returned), `base == tmp`, mismatched offset, `src == tmp`, mixed width.
    {
        // Live temp (`rax` is live at `ret`).
        var c_live: ArrayListUnmanaged(u8) = .empty;
        defer c_live.deinit(a);
        try x86.enc.loadBase64(&c_live, a, .rax, .rdi, 8);
        try x86.enc.subImm64(&c_live, a, .rax, 1);
        try x86.enc.storeBase64(&c_live, a, .rax, .rdi, 8);
        try x86.enc.ret(&c_live, a);
        const orig_live = try a.dupe(u8, c_live.items);
        defer a.free(orig_live);
        try optimize(arena.allocator(), a, &c_live, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_live, c_live.items);

        // `base == tmp`: store targets updated `[rdi+8]`, not original `[rdi+8]`.
        var c_base: ArrayListUnmanaged(u8) = .empty;
        defer c_base.deinit(a);
        try x86.enc.loadBase64(&c_base, a, .rdi, .rdi, 8);
        try x86.enc.subImm64(&c_base, a, .rdi, 1);
        try x86.enc.storeBase64(&c_base, a, .rdi, .rdi, 8);
        try x86.enc.ret(&c_base, a);
        const orig_base = try a.dupe(u8, c_base.items);
        defer a.free(orig_base);
        try optimize(arena.allocator(), a, &c_base, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_base, c_base.items);

        // Mismatched displacement (`[rdi+8]` vs `[rdi+16]`).
        var c_diff: ArrayListUnmanaged(u8) = .empty;
        defer c_diff.deinit(a);
        try x86.enc.loadBase64(&c_diff, a, .rsi, .rdi, 8);
        try x86.enc.subImm64(&c_diff, a, .rsi, 1);
        try x86.enc.storeBase64(&c_diff, a, .rsi, .rdi, 16);
        try x86.enc.ret(&c_diff, a);
        const orig_diff = try a.dupe(u8, c_diff.items);
        defer a.free(orig_diff);
        try optimize(arena.allocator(), a, &c_diff, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_diff, c_diff.items);

        // Self-operand `add rsi, rsi`: `[mem] + [mem]` is not `add [mem], rsi`.
        var c_self: ArrayListUnmanaged(u8) = .empty;
        defer c_self.deinit(a);
        try x86.enc.loadBase64(&c_self, a, .rsi, .rdi, 8);
        try x86.enc.addReg64(&c_self, a, .rsi, .rsi);
        try x86.enc.storeBase64(&c_self, a, .rsi, .rdi, 8);
        try x86.enc.ret(&c_self, a);
        const orig_self = try a.dupe(u8, c_self.items);
        defer a.free(orig_self);
        try optimize(arena.allocator(), a, &c_self, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_self, c_self.items);

        // Mixed width: 32-bit load/store with 64-bit `sub` (64-bit flags differ from 32-bit).
        var c_mix: ArrayListUnmanaged(u8) = .empty;
        defer c_mix.deinit(a);
        try x86.enc.loadBase32(&c_mix, a, .rsi, .rdi, 8);
        try x86.enc.subImm64(&c_mix, a, .rsi, 1);
        try x86.enc.storeBase32(&c_mix, a, .rsi, .rdi, 8);
        try x86.enc.ret(&c_mix, a);
        const orig_mix = try a.dupe(u8, c_mix.items);
        defer a.free(orig_mix);
        try optimize(arena.allocator(), a, &c_mix, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_mix, c_mix.items);
    }
}

test "foldTestAllOnes and compactTestImm8 shrink test-imm and unlock downstream folding" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. `test r32, 0xffffffff` and `test r64, -1` fold to `test r32, r32` / `test r64, r64`,
    //    and `mov rdi, rax; test edi, 0xffffffff; jne` composes with `deadMovePass` -> `test eax, eax; jne`.
    {
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.movReg64(&c, a, .rdi, .rax);
        try x86.enc.testImm32(&c, a, .rdi, 0xffff_ffff);
        try x86.enc.jccRel8(&c, a, .ne, 1);
        try x86.enc.ret(&c, a);
        try x86.enc.ret(&c, a);
        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0x85, 0xc0, 0x75, 0x01, 0xc3, 0xc3 }, c.items);

        var c64: ArrayListUnmanaged(u8) = .empty;
        defer c64.deinit(a);
        try x86.enc.testImm64(&c64, a, .r8, -1);
        try x86.enc.jccRel8(&c64, a, .s, 1);
        try x86.enc.ret(&c64, a);
        try x86.enc.ret(&c64, a);
        try optimize(arena.allocator(), a, &c64, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0x4d, 0x85, 0xc0, 0x78, 0x01, 0xc3, 0xc3 }, c64.items);
    }
    // 2. `test r32/r64, imm` in `0..0x7f` compacts to 2B (`al`), 3B (`bl`), and 4B (`dil`/`r8b`),
    //    even with SF-reading `js`; `0x80..0xff` compacts only for ZF-only consumers (`je`/`jne`) and NOT `js`.
    {
        var c_al: ArrayListUnmanaged(u8) = .empty;
        defer c_al.deinit(a);
        try x86.enc.testImm32(&c_al, a, .rax, 0x10);
        try x86.enc.jccRel8(&c_al, a, .s, 1);
        try x86.enc.ret(&c_al, a);
        try x86.enc.ret(&c_al, a);
        try optimize(arena.allocator(), a, &c_al, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, &.{ 0xa8, 0x10, 0x78, 0x01, 0xc3, 0xc3 }, c_al.items);

        var c_regs: ArrayListUnmanaged(u8) = .empty;
        defer c_regs.deinit(a);
        try x86.enc.testImm32(&c_regs, a, .rbx, 0x2);
        try x86.enc.jccRel8(&c_regs, a, .e, 10);
        try x86.enc.testImm64(&c_regs, a, .rdi, 0x80);
        try x86.enc.jccRel8(&c_regs, a, .ne, 1);
        try x86.enc.ret(&c_regs, a);
        try x86.enc.testImm32(&c_regs, a, .r8, 0x4);
        try x86.enc.jccRel8(&c_regs, a, .e, 1);
        try x86.enc.ret(&c_regs, a);
        try x86.enc.ret(&c_regs, a);
        try optimize(arena.allocator(), a, &c_regs, .{}, .strict, .{ .win = false });
        // `f6 c3 02` (`test bl, 2`), `74 07` (`je +7`), `40 f6 c7 80` (`test dil, 0x80`), `75 01`, `c3`,
        // `41 f6 c0 04` (`test r8b, 4`), `74 01`, `c3`, `c3`
        try testing.expectEqualSlices(
            u8,
            &.{
                0xf6, 0xc3, 0x02, 0x74, 0x07, 0x40, 0xf6, 0xc7, 0x80, 0x75, 0x01, 0xc3, 0x41, 0xf6, 0xc0, 0x04, 0x74,
                0x01, 0xc3, 0xc3,
            },
            c_regs.items,
        );
    }
    // 3. Negative controls: `0x80` with `js` (SF differs between 8-bit and 32-bit) and `0x100` MUST NOT compact.
    {
        var c_sf: ArrayListUnmanaged(u8) = .empty;
        defer c_sf.deinit(a);
        try x86.enc.testImm32(&c_sf, a, .rax, 0x80);
        try x86.enc.jccRel8(&c_sf, a, .s, 1);
        try x86.enc.ret(&c_sf, a);
        try x86.enc.ret(&c_sf, a);
        const orig_sf = try a.dupe(u8, c_sf.items);
        defer a.free(orig_sf);
        try optimize(arena.allocator(), a, &c_sf, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_sf, c_sf.items);

        var c_wide: ArrayListUnmanaged(u8) = .empty;
        defer c_wide.deinit(a);
        try x86.enc.testImm32(&c_wide, a, .rbx, 0x100);
        try x86.enc.jccRel8(&c_wide, a, .e, 1);
        try x86.enc.ret(&c_wide, a);
        try x86.enc.ret(&c_wide, a);
        const orig_wide = try a.dupe(u8, c_wide.items);
        defer a.free(orig_wide);
        try optimize(arena.allocator(), a, &c_wide, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_wide, c_wide.items);
    }
    // 4. Compacted 8-bit `test` (`0xf6 /0` and `0xa8`) still permits hoisting `xor eax, eax` ahead of `test`.
    {
        var c_hoist: ArrayListUnmanaged(u8) = .empty;
        defer c_hoist.deinit(a);
        try x86.enc.testImm32(&c_hoist, a, .rdi, 1);
        try x86.enc.movImm32(&c_hoist, a, .rax, 0);
        try x86.enc.setccReg(&c_hoist, a, .ne, .rax);
        try x86.enc.ret(&c_hoist, a);
        try optimize(arena.allocator(), a, &c_hoist, .{}, .strict, .{ .win = false });
        // `xor eax, eax` (`31 c0`) hoisted before `test dil, 1` (`40 f6 c7 01`); `setne al` (`0f 95 c0`); `ret` (`c3`).
        try testing.expectEqualSlices(
            u8,
            &.{ 0x31, 0xc0, 0x40, 0xf6, 0xc7, 0x01, 0x0f, 0x95, 0xc0, 0xc3 },
            c_hoist.items,
        );

        var c_hoist_al: ArrayListUnmanaged(u8) = .empty;
        defer c_hoist_al.deinit(a);
        try x86.enc.testImm32(&c_hoist_al, a, .rax, 1);
        try x86.enc.movImm32(&c_hoist_al, a, .rdx, 0);
        try x86.enc.setccReg(&c_hoist_al, a, .ne, .rdx);
        try x86.enc.ret(&c_hoist_al, a);
        try optimize(arena.allocator(), a, &c_hoist_al, .{}, .strict, .{ .win = false });
        // `xor edx, edx` (`31 d2`) hoisted before `test al, 1` (`a8 01`); `setne dl` (`0f 95 c2`); `ret` (`c3`).
        try testing.expectEqualSlices(u8, &.{ 0x31, 0xd2, 0xa8, 0x01, 0x0f, 0x95, 0xc2, 0xc3 }, c_hoist_al.items);

        // Negative controls: hoisting `xor` ahead of compacted `0xa8` / `0xf6 /0` reading the same register is blocked.
        var c_no_hoist_al: ArrayListUnmanaged(u8) = .empty;
        defer c_no_hoist_al.deinit(a);
        try x86.enc.testImm32(&c_no_hoist_al, a, .rax, 1);
        try x86.enc.movImm32(&c_no_hoist_al, a, .rax, 0);
        try x86.enc.setccReg(&c_no_hoist_al, a, .ne, .rax);
        try x86.enc.ret(&c_no_hoist_al, a);
        try optimize(arena.allocator(), a, &c_no_hoist_al, .{}, .strict, .{ .win = false });
        // `test al, 1` (`a8 01`); `mov eax, 0` (`b8 00 00 00 00`); `setne al` (`0f 95 c0`); `ret` (`c3`).
        try testing.expectEqualSlices(
            u8,
            &.{ 0xa8, 0x01, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x95, 0xc0, 0xc3 },
            c_no_hoist_al.items,
        );

        var c_no_hoist_r8: ArrayListUnmanaged(u8) = .empty;
        defer c_no_hoist_r8.deinit(a);
        try x86.enc.testImm32(&c_no_hoist_r8, a, .r8, 1);
        try x86.enc.movImm32(&c_no_hoist_r8, a, .r8, 0);
        try x86.enc.setccReg(&c_no_hoist_r8, a, .ne, .r8);
        try x86.enc.ret(&c_no_hoist_r8, a);
        try optimize(arena.allocator(), a, &c_no_hoist_r8, .{}, .strict, .{ .win = false });
        // `test r8b, 1` (`41 f6 c0 01`); `mov r8d, 0` (`41 b8 00 00 00 00`); `setne r8b` (`41 0f 95 c0`); `ret` (`c3`).
        try testing.expectEqualSlices(
            u8,
            &.{ 0x41, 0xf6, 0xc0, 0x01, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0f, 0x95, 0xc0, 0xc3 },
            c_no_hoist_r8.items,
        );
    }
}

test "hoistBranchPrefixPass hoists identical arm prefixes and eliminates jump trampolines" {
    const a = testing.allocator;
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();

    // 1. Flag-writing `xor edi, edi` duplicated on both arms of `cmp rdx, r9; jae` hoists ahead of `cmp`,
    //    preserving `cmp+jae` macro-fusion and letting `controlFlow` collapse both trampolines.
    {
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.cmpReg64(&c, a, .rdx, .r9);
        try x86.enc.jccRel32(&c, a, .ae, 0);
        const j_taken = c.items.len;
        try x86.enc.xorReg32(&c, a, .rdi, .rdi);
        try x86.enc.jmpRel32(&c, a, 0);
        const j_fall = c.items.len;
        try image.patch(&c, j_taken, @intCast(c.items.len));
        try x86.enc.xorReg32(&c, a, .rdi, .rdi);
        try x86.enc.jmpRel32(&c, a, 0);
        const j_exit = c.items.len;
        try image.patch(&c, j_fall, @intCast(c.items.len));
        try x86.enc.addImm64(&c, a, .rdi, 1);
        try x86.enc.movReg64(&c, a, .rax, .rdi);
        try x86.enc.ret(&c, a);
        try image.patch(&c, j_exit, @intCast(c.items.len));
        try x86.enc.addImm64(&c, a, .rdi, 2);
        try x86.enc.movReg64(&c, a, .rax, .rdi);
        try x86.enc.ret(&c, a);

        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });

        var want: ArrayListUnmanaged(u8) = .empty;
        defer want.deinit(a);
        try x86.enc.xorReg32(&want, a, .rdi, .rdi);
        try x86.enc.cmpReg64(&want, a, .rdx, .r9);
        try x86.enc.jccRel8(&want, a, .ae, 8);
        try x86.enc.addImm64(&want, a, .rdi, 1);
        try x86.enc.movReg64(&want, a, .rax, .rdi);
        try x86.enc.ret(&want, a);
        try x86.enc.addImm64(&want, a, .rdi, 2);
        try x86.enc.movReg64(&want, a, .rax, .rdi);
        try x86.enc.ret(&want, a);
        try testing.expectEqualSlices(u8, want.items, c.items);
    }

    // 2. Multi-instruction identical prefix (`mov r10, rcx; xor edi, edi`) hoists in order ahead of `cmp`.
    {
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.cmpReg64(&c, a, .rdx, .r9);
        try x86.enc.jccRel32(&c, a, .e, 0);
        const j_taken = c.items.len;
        try x86.enc.movReg64(&c, a, .r10, .rcx);
        try x86.enc.xorReg32(&c, a, .rdi, .rdi);
        try x86.enc.jmpRel32(&c, a, 0);
        const j_fall = c.items.len;
        try image.patch(&c, j_taken, @intCast(c.items.len));
        try x86.enc.movReg64(&c, a, .r10, .rcx);
        try x86.enc.xorReg32(&c, a, .rdi, .rdi);
        try x86.enc.jmpRel32(&c, a, 0);
        const j_exit = c.items.len;
        try image.patch(&c, j_fall, @intCast(c.items.len));
        try x86.enc.addReg64(&c, a, .rdi, .r10);
        try x86.enc.movReg64(&c, a, .rax, .rdi);
        try x86.enc.ret(&c, a);
        try image.patch(&c, j_exit, @intCast(c.items.len));
        try x86.enc.subReg64(&c, a, .r10, .rdi);
        try x86.enc.movReg64(&c, a, .rax, .r10);
        try x86.enc.ret(&c, a);

        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });

        var want: ArrayListUnmanaged(u8) = .empty;
        defer want.deinit(a);
        try x86.enc.movReg64(&want, a, .r10, .rcx);
        try x86.enc.xorReg32(&want, a, .rdi, .rdi);
        try x86.enc.cmpReg64(&want, a, .rdx, .r9);
        try x86.enc.jccRel8(&want, a, .e, 7);
        try x86.enc.addReg64(&want, a, .rdi, .r10);
        try x86.enc.movReg64(&want, a, .rax, .rdi);
        try x86.enc.ret(&want, a);
        try x86.enc.subReg64(&want, a, .r10, .rdi);
        try x86.enc.movReg64(&want, a, .rax, .r10);
        try x86.enc.ret(&want, a);
        try testing.expectEqualSlices(u8, want.items, c.items);
    }

    // 3. Flag-preserving trampoline copy writing a `cmp`-read register hoists between `cmp` and `jcc`.
    {
        var c: ArrayListUnmanaged(u8) = .empty;
        defer c.deinit(a);
        try x86.enc.cmpReg64(&c, a, .rdi, .rsi);
        try x86.enc.jccRel32(&c, a, .e, 0);
        const j_taken = c.items.len;
        try x86.enc.movReg64(&c, a, .rdi, .rcx);
        try x86.enc.jmpRel32(&c, a, 0);
        const j_fall = c.items.len;
        try image.patch(&c, j_taken, @intCast(c.items.len));
        try x86.enc.movReg64(&c, a, .rdi, .rcx);
        try x86.enc.jmpRel32(&c, a, 0);
        const j_exit = c.items.len;
        try image.patch(&c, j_fall, @intCast(c.items.len));
        try x86.enc.addImm64(&c, a, .rdi, 1);
        try x86.enc.movReg64(&c, a, .rax, .rdi);
        try x86.enc.ret(&c, a);
        try image.patch(&c, j_exit, @intCast(c.items.len));
        try x86.enc.addImm64(&c, a, .rdi, 2);
        try x86.enc.movReg64(&c, a, .rax, .rdi);
        try x86.enc.ret(&c, a);

        try optimize(arena.allocator(), a, &c, .{}, .strict, .{ .win = false });

        var want: ArrayListUnmanaged(u8) = .empty;
        defer want.deinit(a);
        try x86.enc.cmpReg64(&want, a, .rdi, .rsi);
        try x86.enc.movReg64(&want, a, .rdi, .rcx);
        try x86.enc.jccRel8(&want, a, .e, 8);
        try x86.enc.addImm64(&want, a, .rdi, 1);
        try x86.enc.movReg64(&want, a, .rax, .rdi);
        try x86.enc.ret(&want, a);
        try x86.enc.addImm64(&want, a, .rdi, 2);
        try x86.enc.movReg64(&want, a, .rax, .rdi);
        try x86.enc.ret(&want, a);
        try testing.expectEqualSlices(u8, want.items, c.items);
    }

    // 4. Negative controls:
    //    (a) `xor` whose flags are observed (`sete al`) must NOT hoist ahead of `cmp`.
    //    (b) `xor` writing a register read by `cmp` must NOT hoist.
    //    (c) Single non-trampoline copy writing a `cmp`-read register keeps `cmp+jcc` macro-fusion intact.
    //    (d) Taken target reachable by fallthrough (not sole predecessor) must NOT hoist.
    {
        var c_flags: ArrayListUnmanaged(u8) = .empty;
        defer c_flags.deinit(a);
        try x86.enc.cmpReg64(&c_flags, a, .rdx, .r9);
        try x86.enc.jccRel8(&c_flags, a, .ae, 6);
        try x86.enc.xorReg32(&c_flags, a, .rdi, .rdi);
        try x86.enc.setccReg(&c_flags, a, .e, .rax);
        try x86.enc.ret(&c_flags, a);
        try x86.enc.xorReg32(&c_flags, a, .rdi, .rdi);
        try x86.enc.movReg64(&c_flags, a, .rax, .rdi);
        try x86.enc.ret(&c_flags, a);
        const orig_flags = try a.dupe(u8, c_flags.items);
        defer a.free(orig_flags);
        try optimize(arena.allocator(), a, &c_flags, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_flags, c_flags.items);

        var c_war: ArrayListUnmanaged(u8) = .empty;
        defer c_war.deinit(a);
        try x86.enc.cmpReg64(&c_war, a, .rdi, .r9);
        try x86.enc.jccRel8(&c_war, a, .ae, 6);
        try x86.enc.xorReg32(&c_war, a, .rdi, .rdi);
        try x86.enc.movReg64(&c_war, a, .rax, .rdi);
        try x86.enc.ret(&c_war, a);
        try x86.enc.xorReg32(&c_war, a, .rdi, .rdi);
        try x86.enc.addReg64(&c_war, a, .rax, .rdi);
        try x86.enc.ret(&c_war, a);
        const orig_war = try a.dupe(u8, c_war.items);
        defer a.free(orig_war);
        try optimize(arena.allocator(), a, &c_war, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_war, c_war.items);

        var c_fuse: ArrayListUnmanaged(u8) = .empty;
        defer c_fuse.deinit(a);
        try x86.enc.cmpReg64(&c_fuse, a, .rdi, .rsi);
        try x86.enc.jccRel8(&c_fuse, a, .e, 7);
        try x86.enc.movReg64(&c_fuse, a, .rdi, .rcx);
        try x86.enc.xorReg64(&c_fuse, a, .rdi, .r8);
        try x86.enc.ret(&c_fuse, a);
        try x86.enc.movReg64(&c_fuse, a, .rdi, .rcx);
        try x86.enc.orReg64(&c_fuse, a, .rdi, .r8);
        try x86.enc.ret(&c_fuse, a);
        const orig_fuse = try a.dupe(u8, c_fuse.items);
        defer a.free(orig_fuse);
        try optimize(arena.allocator(), a, &c_fuse, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_fuse, c_fuse.items);

        var c_fall: ArrayListUnmanaged(u8) = .empty;
        defer c_fall.deinit(a);
        try x86.enc.cmpReg64(&c_fall, a, .rdx, .r9);
        try x86.enc.jccRel8(&c_fall, a, .ae, 5);
        try x86.enc.xorReg32(&c_fall, a, .rdi, .rdi);
        try x86.enc.movReg64(&c_fall, a, .rax, .rdi);
        // Falls through into taken target!
        try x86.enc.xorReg32(&c_fall, a, .rdi, .rdi);
        try x86.enc.addImm64(&c_fall, a, .rax, 1);
        try x86.enc.ret(&c_fall, a);
        const orig_fall = try a.dupe(u8, c_fall.items);
        defer a.free(orig_fall);
        try optimize(arena.allocator(), a, &c_fall, .{}, .strict, .{ .win = false });
        try testing.expectEqualSlices(u8, orig_fall, c_fall.items);

        // (e) Shared store after `ucomisd` must NOT hoist ahead of `ucomisd` (hoists between `ucomisd` and `jcc`).
        var c_fp_store: ArrayListUnmanaged(u8) = .empty;
        defer c_fp_store.deinit(a);
        // `ucomisd xmm0, xmm1` (`66 0f 2e c1`)
        try c_fp_store.appendSlice(a, &.{ 0x66, 0x0f, 0x2e, 0xc1 });
        try x86.enc.jccRel8(&c_fp_store, a, .e, 8);
        try x86.enc.storeBase64(&c_fp_store, a, .rax, .rdi, 0);
        try x86.enc.addImm64(&c_fp_store, a, .rax, 1);
        try x86.enc.ret(&c_fp_store, a);
        try x86.enc.storeBase64(&c_fp_store, a, .rax, .rdi, 0);
        try x86.enc.addImm64(&c_fp_store, a, .rax, 2);
        try x86.enc.ret(&c_fp_store, a);
        try optimize(arena.allocator(), a, &c_fp_store, .{}, .strict, .{ .win = false });
        var w_fp_store: ArrayListUnmanaged(u8) = .empty;
        defer w_fp_store.deinit(a);
        try w_fp_store.appendSlice(a, &.{ 0x66, 0x0f, 0x2e, 0xc1 });
        try x86.enc.storeBase64(&w_fp_store, a, .rax, .rdi, 0);
        try x86.enc.jccRel8(&w_fp_store, a, .e, 5);
        try x86.enc.addImm64(&w_fp_store, a, .rax, 1);
        try x86.enc.ret(&w_fp_store, a);
        try x86.enc.addImm64(&w_fp_store, a, .rax, 2);
        try x86.enc.ret(&w_fp_store, a);
        try testing.expectEqualSlices(u8, w_fp_store.items, c_fp_store.items);
    }
}
