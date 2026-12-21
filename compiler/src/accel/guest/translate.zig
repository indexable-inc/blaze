//! Relocate reachable native instructions only. Calls carry small return IDs,
//! never host addresses. A forged ID can only reach a listed continuation.
const std = @import("std");
const Module = @import("../../codegen/aarch64.zig").CompiledModule;
const enc = @import("../../codegen/aarch64/enc.zig");
const leave = @import("../inproc_sfi_exec.zig").leave;
const region = @import("region.zig");
const scratch = 20;
const lr = 21;
const sp = 22;
const Patch = struct { site: usize, target: usize };
const Builder = struct {
    a: std.mem.Allocator,
    words: std.ArrayList(u32) = .empty,
    patches: std.ArrayList(Patch) = .empty,
    returns: std.ArrayList(usize) = .empty,
    calls: std.ArrayList(usize) = .empty,
    offsets: std.AutoHashMapUnmanaged(usize, usize) = .empty,

    fn emit(b: *Builder, w: u32) !void {
        if (b.words.items.len >= 16384) return error.ImageTooLarge;
        try b.words.append(b.a, w);
    }
    fn branch(b: *Builder, w: u32, target: usize) !void {
        try b.patches.append(b.a, .{ .site = b.words.items.len, .target = target });
        try b.emit(w);
    }
    fn pointer(b: *Builder, r: u5, offset: u32) !void {
        _ = try native(r);
        if (r == 31) return error.BadPointer;
        try b.emit(enc.movz(r, @truncate(offset), 0));
        try b.emit(enc.movk(r, @truncate(offset >> 16), 1));
        try b.emit(0x8b204340 | (@as(u32, r) << 16) | r); // add xd, x26, wd, uxtw
    }
    fn memory(b: *Builder, d: u5, n: u5, size: u2, load: bool, offset: i32) !void {
        const base = if (n == 31) @as(u5, sp) else try native(n);
        var index = base;
        if (offset != 0) {
            if (@abs(offset) > 4095) return error.FrameOffsetTooLarge;
            try b.emit(if (offset < 0) enc.subImm(scratch, base, @intCast(-offset), false) else enc.addImm(scratch, base, @intCast(offset), false));
            index = scratch;
        }
        const data = if (d == 30) @as(u5, lr) else try native(d);
        try b.emit(0x38204b40 | (@as(u32, size) << 30) | (@as(u32, @intFromBool(load)) << 22) | (@as(u32, index) << 16) | data);
    }
};
fn native(r: u5) !u5 {
    if (r < 18 or r == 19 or r == 29 or r == 31) return r;
    return error.ReservedNativeRegister;
}

// Recognize only the compiler's panic callback materialization. Never call
// the host address or copy it to the executable guest.
fn panicExit(code: []const u32) bool {
    var value: u64 = 0;
    for (code[0..@min(code.len, 5)], 0..) |w, i| {
        if (w == 0xd63f0220) return value == @intFromPtr(&@import("../../codegen/jit.zig").blazeTestPanicUnwind);
        const op: u32 = if (i == 0) 0xd2800011 else 0xf2800011;
        if (w & 0xff80001f != op) return false;
        value |= @as(u64, (w >> 5) & 65535) << @intCast((w >> 21 & 3) * 16);
    }
    return false;
}
fn destination(pc: usize, delta: i32, len: usize) !usize {
    const target = @as(i64, @intCast(pc)) + delta;
    if (target < 0 or target >= len) return error.BranchOutOfBounds;
    return @intCast(target);
}

fn block(b: *Builder, m: *const Module, start: usize) !void {
    const code = m.words.items[0..m.code_words];
    var pc = start;
    while (pc < code.len) : (pc += 1) {
        if (b.offsets.contains(pc)) return b.branch(enc.b(0), pc);
        try b.offsets.put(b.a, pc, b.words.items.len);
        // BC.cond has the same architectural behavior as B.cond.
        const w = if (code[pc] & 0xff000010 == 0x54000010) code[pc] & 0xffffffef else code[pc];
        const d: u5 = @truncate(w);
        const n: u5 = @truncate(w >> 5);
        const rm: u5 = @truncate(w >> 16);
        if (pc * 4 == (m.guest_alloc orelse 0xffffffff) or pc * 4 == (m.guest_free orelse 0xffffffff)) {
            const call: @import("heap.zig").Call = if (pc * 4 == (m.guest_alloc orelse 0xffffffff)) .allocate else .free;
            try b.emit(enc.movz(1, @backingInt(call), 0));
            try b.emit(@import("../inproc_sfi_exec.zig").gate);
            try b.returns.append(b.a, b.words.items.len);
            return b.emit(enc.b(0));
        }
        if (w == enc.RET) {
            try b.returns.append(b.a, b.words.items.len);
            return b.emit(enc.b(0));
        }
        if (w & 0x9f000000 == 0x90000000) {
            const pages: i21 = @bitCast(@as(u21, @truncate(((w >> 5 & 0x7ffff) << 2) | (w >> 29 & 3))));
            const page = ((@as(i64, @intCast(pc)) >> 10) + pages) * 4096;
            if (page < 0 or page >= @as(i64, @intCast(m.words.items.len)) * 4 or page > 0xffffffff - region.image) return error.InvalidRelocation;
            try b.pointer(d, region.image + @as(u32, @intCast(page)));
            continue;
        }
        if (w == enc.NOP) {
            for (m.extern_patches.items) |p| if (p.word_idx == pc) return error.ForeignCall;
            for (m.global_patches.items) |p| {
                if (p.word_idx != pc) continue;
                // Without a catch frame the panic path always takes the zero
                // branch. Reject other accesses to catch state, including installs.
                if (p.offset != @import("../../sema/runtime_helpers.zig").CATCH_TOP_OFF) {
                    if (p.offset >= region.stack) return error.UnsupportedGlobal;
                    try b.pointer(p.rd, region.globals + p.offset);
                    break;
                }
                if (code.len - pc < 7) return error.CatchUnwind;
                const load = code[pc + 4];
                const cb = code[pc + 5];
                if (load & 0xffffffe0 != 0xf9400000 | (@as(u32, p.rd) << 5) or cb & 0xff00001f != 0xb4000000 | (load & 31)) return error.CatchUnwind;
                const target = try destination(pc + 5, @as(i19, @truncate(@as(i32, @bitCast(cb)) >> 5)), code.len);
                if (!panicExit(code[target..]) and !(target + 1 < code.len and code[target] & 0xff80001f == 0xd2800000 and panicExit(code[target + 1 ..]))) return error.CatchUnwind;
                try b.emit(enc.movz(0, 1, 0));
                return b.emit(leave);
            }
            continue;
        }
        if (panicExit(code[pc..])) {
            try b.emit(enc.movz(0, 1, 0));
            return b.emit(leave);
        }
        if (w & 0x7c000000 == 0x14000000) {
            const target = try destination(pc, @as(i26, @truncate(@as(i32, @bitCast(w)))), code.len);
            if (w >> 31 == 0) return b.branch(enc.b(0), target);
            if (b.calls.items.len >= 4095) return error.TooManyCalls;
            try b.calls.append(b.a, b.words.items.len + 2);
            try b.emit(enc.movz(lr, @intCast(b.calls.items.len), 0));
            try b.branch(enc.b(0), target);
            continue;
        }
        if (w & 0x7e000000 == 0x34000000 or w & 0xff000010 == 0x54000000) {
            if (w & 0x7e000000 == 0x34000000) _ = try native(d);
            try b.branch(w & 0xff00001f, try destination(pc, @as(i19, @truncate(@as(i32, @bitCast(w)) >> 5)), code.len));
            continue;
        }
        const load = w & 0x400000 != 0;
        if (w & 0xff800000 == 0xa9000000) {
            const offset: i32 = @as(i7, @truncate(@as(i32, @bitCast(w)) >> 15));
            const other: u5 = @truncate(w >> 10);
            // Read the address register last if it is also a destination.
            if (load and n == d and n != 31) {
                try b.memory(other, n, 3, load, offset * 8 + 8);
                try b.memory(d, n, 3, load, offset * 8);
            } else {
                try b.memory(d, n, 3, load, offset * 8);
                try b.memory(other, n, 3, load, offset * 8 + 8);
            }
            continue;
        }
        const size: u2 = @truncate(w >> 30);
        // No other thread can access this lane. Lower the backend's
        // exclusive sequences to uncontended loads and stores.
        if (w == enc.clrex() or w == enc.dmbIsh()) continue;
        if (w & 0x3ffffc00 == 0x08dffc00 or w & 0x3ffffc00 == 0x089ffc00 or w & 0x3ffffc00 == 0x085ffc00) {
            try b.memory(d, n, size, load, 0);
            continue;
        }
        if (w & 0x3fe0fc00 == 0x0800fc00) {
            try b.memory(d, n, size, false, 0);
            try b.emit(enc.movz(try native(rm), 0, 0));
            continue;
        }
        if (w & 0x3f800000 == 0x39000000) {
            try b.memory(d, n, size, load, @intCast((w >> 10 & 4095) << size));
            continue;
        }
        if (w & 0x3fa00c00 == 0x38000000) {
            try b.memory(d, n, size, load, @as(i9, @truncate(@as(i32, @bitCast(w)) >> 12)));
            continue;
        }
        if (w & 0x3fa0ec00 == 0x38206800) {
            if (n == 31) return error.UnsupportedIndex;
            try b.emit(enc.addRegLsl(scratch, try native(n), try native(rm), if (w & 4096 != 0) size else 0));
            try b.emit(0x38204b40 | (w & 0xc0400000) | (scratch << 16) | try native(d));
            continue;
        }
        if (w & 0xff800000 == 0x3d800000) {
            const base = if (n == 31) @as(u5, sp) else try native(n);
            const off = (w >> 10 & 4095) * 16;
            if (off > 4095) return error.FrameOffsetTooLarge;
            try b.emit(enc.addImm(scratch, base, @intCast(off), false));
            try b.emit(0x3ca04b40 | (w & 0x400000) | (scratch << 16) | d);
            continue;
        }
        if (w & 0x1f800000 == 0x11000000) {
            const dst = if (d == 31 and w & 0x20000000 == 0) @as(u5, sp) else try native(d);
            const src = if (n == 31) @as(u5, sp) else try native(n);
            try b.emit(w & 0xfffffc00 | (@as(u32, src) << 5) | dst);
            continue;
        }
        if (w & 0xffe0001f == 0xd4000001) return error.RawSyscall;
        if (w == 0xd63f0220) {
            if (m.guest_targets.items.len == 0) return error.IndirectCall;
            if (b.calls.items.len >= 4095) return error.TooManyCalls;
            const token = b.calls.items.len + 1;
            try b.emit(enc.movz(lr, @intCast(token), 0));
            for (m.guest_targets.items) |off| {
                if (off / 4 >= code.len or off > 0xffffffff - region.image) return error.BadEntry;
                try b.pointer(16, region.image + off);
                try b.emit(enc.cmpReg(17, 16));
                try b.branch(enc.bCond(.eq, 0), off / 4);
            }
            try b.emit(0xd4200000);
            try b.calls.append(b.a, b.words.items.len);
            continue;
        }
        if (w & 0xfffffc1f == 0xd63f0000) return error.IndirectCall;
        if (w & 0xffe0001f == 0xd4200000) return b.emit(0xd4200000);
        if (w & 0xfffffc00 == 0x4e183c00) {
            _ = try native(d);
            try b.emit(w);
            continue;
        }
        _ = try native(d);
        if (w & 0x1f800000 != 0x12800000) {
            _ = try native(n);
            if (w & 0x1f000000 != 0x13000000 and w & 0x1f000000 != 0x12000000) _ = try native(rm);
            if (w & 0x7fe00000 == 0x1b000000) _ = try native(@truncate(w >> 10));
        }
        try b.emit(w);
    }
    return error.Fallthrough;
}

pub fn translate(a: std.mem.Allocator, m: *const Module, id: u32) ![]const u32 {
    if (id >= m.fn_byte_offsets.items.len or m.code_words > m.words.items.len) return error.BadEntry;
    var b = Builder{ .a = a };
    try b.emit(0x91408356); // add x22, x26, #32, lsl #12
    try block(&b, m, m.fn_byte_offsets.items[id] / 4);
    var i: usize = 0;
    while (i < b.patches.items.len) : (i += 1) {
        const p = b.patches.items[i];
        if (!b.offsets.contains(p.target)) try block(&b, m, p.target);
        const w = &b.words.items[p.site];
        const delta: i32 = @as(i32, @intCast(b.offsets.get(p.target).?)) - @as(i32, @intCast(p.site));
        w.* |= if (w.* == enc.b(0)) enc.b(@intCast(delta)) else (@as(u32, @bitCast(delta)) & 0x7ffff) << 5;
    }
    for (b.returns.items) |site| b.words.items[site] = enc.b(@intCast(b.words.items.len - site));
    for (b.calls.items, 1..) |cont, token| {
        try b.emit(enc.cmpImm(lr, @intCast(token)));
        try b.emit(enc.bCond(.eq, @as(i19, @intCast(cont)) - @as(i19, @intCast(b.words.items.len))));
    }
    if (b.calls.items.len != 0) {
        try b.emit(enc.cbz(lr, 2));
        try b.emit(0xd4200000);
    }
    try b.emit(enc.movz(0, 0, 0));
    try b.emit(leave);
    const words = b.words.items;
    try @import("verify.zig").check(words, words.len, false, true);
    var size = words.len;
    for (words) |w| {
        if ((w & 0xfc000000 == 0x14000000 and (w & 0x2000000 != 0 or w == enc.b(0))) or ((w & 0x7e000000 == 0x34000000 or w & 0xff000010 == 0x54000000) and (w & 0x800000 != 0 or w & 0xffffe0 == 0))) size += 7;
    }
    if (size > 16384) return error.ImageTooLarge;
    return words;
}
