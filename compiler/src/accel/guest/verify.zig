//! Guest SP and LR are ordinary registers. No instruction names host SP.
//! Memory always uses a zero-extended index. Only watchdogs may jump back.
const E = @import("../in_daemon_sfi.zig").SfiVerifyError;
fn reg(r: u5) bool {
    return r < 18 or (r >= 19 and r <= 22) or r == 29 or r == 31;
}
fn instruction(w: u32) E!void {
    const d: u5 = @truncate(w);
    const n: u5 = @truncate(w >> 5);
    const m: u5 = @truncate(w >> 16);
    if (w & 0xffe0ffe0 == 0x8b204340 and reg(d) and d != 31 and d == m) return;
    if (w == 0x91408356 or w == 0xd503201f or w == 0xd503245f) return;
    if (w == 0xd63f0320 or w == 0xd61f02e0 or w & 0xffc003ff == 0xf100037b) return error.ReservedGate;
    if (w & 0x0a000000 == 0x08000000) {
        if (w & 0xffa0ffe0 == 0x3ca04b40 and reg(m)) return;
        if (w & 0x3fa0ffe0 != 0x38204b40 or !reg(m)) return error.UnconfinedMemoryAccess;
        if (!reg(d)) return error.ForbiddenRegisterClobber;
        return;
    }
    if (w & 0x1f800000 == 0x12800000) {
        if (!reg(d) or d == 31) return error.ForbiddenRegisterClobber;
        if (w & 0x80400000 == 0x00400000 or w & 0x60000000 == 0x20000000) return error.UnsupportedOpcode;
        return;
    }
    if (w & 0x1f800000 == 0x11000000) {
        if (!reg(d) or !reg(n) or n == 31 or (d == 31 and w & 0x20000000 == 0)) return error.ForbiddenRegisterClobber;
        return;
    }
    if (w & 0x1f800000 == 0x12000000 or w & 0x1f800000 == 0x13000000) {
        if (!reg(d) or !reg(n) or d == 31) return error.ForbiddenRegisterClobber;
        return;
    }
    const binary = w & 0xffe0fc00;
    switch (binary) {
        0x4ee08400, 0x4ea08400, 0x4ea09400, 0x4e60d400, 0x4e60cc00, 0x4e201c00, 0x4e000000, 0x6e20a400, 0x4ea09c00, 0x4e801800, 0x4ea0bc00, 0x2ea08000, 0x6e208c00, 0x4ea01c00, 0x6e201c00 => return,
        0x1e602800, 0x1e603800, 0x1e600800, 0x1e601800, 0x1e602000 => return,
        else => {},
    }
    if (w & 0xffe00000 == 0x1f400000) return;
    switch (w & 0xfffffc00) {
        0x1e614000, 0x1e61c000 => return,
        0x9e670000, 0x9e630000, 0x9e620000 => if (reg(n)) return,
        0x4e183c00, 0x9e660000, 0x9e790000, 0x9e780000 => if (reg(d)) return,
        else => {},
    }
    if (!reg(d) or !reg(n) or !reg(m)) return error.ForbiddenRegisterClobber;
    if (w & 0x1f200000 == 0x0b000000 or w & 0x1f000000 == 0x0a000000 or w & 0x3fe00800 == 0x1a800000) return;
    if (w & 0x7fe00000 == 0x1b000000 and reg(@truncate(w >> 10))) return;
    if (binary == 0x9bc07c00 or binary == 0x9b407c00 or binary == 0x9ac06400) return;
    switch (binary & 0x7fffffff) {
        0x1ac00800, 0x1ac00c00, 0x1ac02000, 0x1ac02400, 0x1ac02800, 0x1ac02c00 => return,
        else => return error.UnsupportedOpcode,
    }
}

pub fn verify(words: []const u32, body: usize, final: bool) E!void {
    return check(words, body, final, false);
}
pub fn check(words: []const u32, body: usize, final: bool, compiled: bool) E!void {
    if (body == 0) return error.EmptyCode;
    if (body > words.len or (words.len - body) % 7 != 0) return error.BranchOutOfBounds;
    for (words[0..body], 0..) |w, pc| {
        if (w == 0xd61f0300 or w == 0xd4200000) continue;
        const jump = w & 0xfc000000 == 0x14000000;
        const cb = w & 0x7e000000 == 0x34000000;
        if (jump or cb or w & 0xff000010 == 0x54000000) {
            if (cb and !reg(@truncate(w))) return error.ForbiddenRegisterClobber;
            const delta: i64 = if (jump) @as(i26, @bitCast(@as(u26, @truncate(w)))) else @as(i19, @bitCast(@as(u19, @truncate(w >> 5))));
            const target = @as(i64, @intCast(pc)) + delta;
            if ((final and delta <= 0) or target < 0 or target >= words.len or (target >= body and @rem(target - @as(i64, @intCast(body)), 7) != 0)) return error.BranchOutOfBounds;
            if (jump) continue;
        } else if (!(compiled and w == 0xd63f0320)) try instruction(w);
        if (pc + 1 == body) return error.BranchOutOfBounds;
    }
    var i = body;
    while (i < words.len) : (i += 7) {
        const t = words[i..][0..7];
        if (t[0] != 0xd53b421e or t[1] != (if (compiled) @as(u32, 0xd53be054) else 0xd53be059) or t[2] != (if (compiled) @as(u32, 0xeb1b029f) else 0xeb1b033f) or t[3] != 0x54000043 or t[4] != 0xd61f02e0 or t[5] != 0xd51b421e or t[6] & 0xfc000000 != 0x14000000) return error.ForbiddenInstruction;
        const target = @as(i64, @intCast(i + 6)) + @as(i26, @bitCast(@as(u26, @truncate(t[6]))));
        if (target < 0 or target >= body) return error.BranchOutOfBounds;
    }
}
