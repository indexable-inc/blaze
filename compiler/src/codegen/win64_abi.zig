//! Microsoft x64 integer calling convention and position-independent PE entry points.
const std = @import("std");
const pe = @import("pe_coff.zig");
const Allocator = std.mem.Allocator;
const Buf = *std.ArrayListUnmanaged(u8);

pub const Reg = enum(u4) {
    rax,
    rcx,
    rdx,
    rbx,
    rsp,
    rbp,
    rsi,
    rdi,
    r8,
    r9,
    r10,
    r11,
    r12,
    r13,
    r14,
    r15,

    fn low(self: Reg) u8 {
        return @backingInt(self) & 7;
    }

    fn high(self: Reg) u8 {
        return @backingInt(self) >> 3;
    }
};

pub const ARG_REGS = [_]Reg{ .rcx, .rdx, .r8, .r9 };
pub const RET_REG: Reg = .rax;
pub const SHADOW_SPACE = 32;
pub const STACK_ALIGN = 16;
pub const STD_OUTPUT_HANDLE: i32 = -11;

/// stack_args counts arguments beyond the first four. The rounded size must fit u32.
pub fn computeFrameSize(local_bytes: u32, stack_args: u32, pushed_gprs: u32) u32 {
    const minimum = SHADOW_SPACE + @as(u64, stack_args) * 8 + local_bytes;
    const residue: u64 = if (pushed_gprs % 2 == 0) 8 else 0;
    return @intCast(std.mem.alignForward(u64, minimum - residue, STACK_ALIGN) + residue);
}

fn word(b: Buf, a: Allocator, value: u32) !void {
    var bytes: [4]u8 = undefined;
    std.mem.writeInt(u32, &bytes, value, .little);
    try b.appendSlice(a, &bytes);
}

fn adjust(b: Buf, a: Allocator, modrm: u8, amount: u32) !void {
    if (amount > std.math.maxInt(i32)) return error.FrameTooLarge;
    if (amount <= 127) return b.appendSlice(a, &.{ 0x48, 0x83, modrm, @intCast(amount) });
    try b.appendSlice(a, &.{ 0x48, 0x81, modrm });
    try word(b, a, amount);
}

pub fn emitSubRsp(b: Buf, a: Allocator, amount: u32) !void {
    try adjust(b, a, 0xec, amount);
}

pub fn emitAddRsp(b: Buf, a: Allocator, amount: u32) !void {
    try adjust(b, a, 0xc4, amount);
}

fn saveRestore(b: Buf, a: Allocator, op: u8, reg: Reg) !void {
    switch (reg) {
        .rbx, .rbp, .rsi, .rdi, .r12, .r13, .r14, .r15 => {},
        .rax, .rcx, .rdx, .rsp, .r8, .r9, .r10, .r11 => return error.InvalidSavedRegister,
    }
    if (reg.high() != 0) try b.append(a, 0x41);
    try b.append(a, op | reg.low());
}

pub fn emitPrologue(b: Buf, a: Allocator, saved: []const Reg, frame: u32) !void {
    for (saved) |reg| try saveRestore(b, a, 0x50, reg);
    try emitSubRsp(b, a, frame);
}

pub fn emitEpilogue(b: Buf, a: Allocator, saved: []const Reg, frame: u32) !void {
    try emitAddRsp(b, a, frame);
    var i = saved.len;
    while (i != 0) {
        i -= 1;
        try saveRestore(b, a, 0x58, saved[i]);
    }
    try emitRet(b, a);
}

// text_rva addresses byte zero of the instruction buffer.
fn relative(b: Buf, a: Allocator, prefix: []const u8, text_rva: u32, target: u32) !void {
    const next = @as(i64, text_rva) + @as(i64, @intCast(b.items.len + prefix.len + 4));
    const disp = std.math.cast(i32, @as(i64, target) - next) orelse return error.DisplacementOutOfRange;
    try b.appendSlice(a, prefix);
    try word(b, a, @bitCast(disp));
}

/// Append an indirect call and return its entry for LinkInput.extern_patches.
pub fn emitImportCall(b: Buf, a: Allocator, symbol_index: u32) !pe.Patch {
    const next = std.math.cast(u32, b.items.len + 6) orelse return error.DisplacementOutOfRange;
    try emitCallIat(b, a, 0, next);
    return .{ .offset = next - 4, .target = symbol_index };
}

pub fn emitCallIat(b: Buf, a: Allocator, text_rva: u32, target_iat_rva: u32) !void {
    try relative(b, a, &.{ 0xff, 0x15 }, text_rva, target_iat_rva);
}

pub fn emitLeaRip(b: Buf, a: Allocator, dst: Reg, text_rva: u32, target_rva: u32) !void {
    try relative(b, a, &.{ 0x48 | (dst.high() << 2), 0x8d, 0x05 | (dst.low() << 3) }, text_rva, target_rva);
}

pub fn emitMovRegReg64(b: Buf, a: Allocator, dst: Reg, src: Reg) !void {
    try b.appendSlice(a, &.{ 0x48 | (src.high() << 2) | dst.high(), 0x89, 0xc0 | (src.low() << 3) | dst.low() });
}

pub fn emitMovImm32(b: Buf, a: Allocator, dst: Reg, value: u32) !void {
    if (dst.high() != 0) try b.append(a, 0x41);
    try b.append(a, 0xb8 | dst.low());
    try word(b, a, value);
}

pub fn emitXorReg32(b: Buf, a: Allocator, reg: Reg) !void {
    if (reg.high() != 0) try b.append(a, 0x45);
    try b.appendSlice(a, &.{ 0x31, 0xc0 | (reg.low() << 3) | reg.low() });
}

fn stackOperand(b: Buf, a: Allocator, op: u8, reg: Reg, disp: i32) !void {
    const small = std.math.cast(i8, disp);
    const mode: u8 = if (small != null) 0x44 else 0x84;
    try b.appendSlice(a, &.{ 0x48 | (reg.high() << 2), op, mode | (reg.low() << 3), 0x24 });
    if (small) |byte| return b.append(a, @bitCast(byte));
    try word(b, a, @bitCast(disp));
}

pub fn emitLeaRspDisp(b: Buf, a: Allocator, dst: Reg, disp: i32) !void {
    try stackOperand(b, a, 0x8d, dst, disp);
}

pub fn emitStoreStackZero64(b: Buf, a: Allocator, disp: i32) !void {
    try stackOperand(b, a, 0xc7, .rax, disp); // C7 /0 sign-extends imm32.
    try word(b, a, 0);
}

pub fn emitRet(b: Buf, a: Allocator) !void {
    try b.append(a, 0xc3);
}

pub fn emitInt3(b: Buf, a: Allocator) !void {
    try b.append(a, 0xcc);
}

fn entry(b: Buf, a: Allocator, layout: pe.Layout, message_len: ?u32, exit_code: u32) !void {
    const frame = if (message_len != null) computeFrameSize(8, 1, 0) else computeFrameSize(0, 0, 0);
    try emitPrologue(b, a, &.{}, frame);
    if (message_len) |len| {
        try emitMovImm32(b, a, .rcx, @bitCast(STD_OUTPUT_HANDLE));
        try emitCallIat(b, a, layout.text_rva, layout.iatRva(.GetStdHandle));
        try emitMovRegReg64(b, a, .rcx, .rax);
        try emitLeaRip(b, a, .rdx, layout.text_rva, layout.rdataRva(0));
        try emitMovImm32(b, a, .r8, len);
        try emitLeaRspDisp(b, a, .r9, 40);
        try emitStoreStackZero64(b, a, 32);
        try emitCallIat(b, a, layout.text_rva, layout.iatRva(.WriteFile));
        try emitXorReg32(b, a, .rcx);
    } else {
        try emitMovImm32(b, a, .rcx, exit_code);
    }
    try emitCallIat(b, a, layout.text_rva, layout.iatRva(.ExitProcess));
    try emitEpilogue(b, a, &.{}, frame);
}

fn executable(a: Allocator, message: ?[]const u8, code: u32) ![]u8 {
    const data = message orelse "";
    const len: ?u32 = if (message != null) std.math.cast(u32, data.len) orelse return error.MessageTooLarge else null;
    var scratch: [128]u8 = undefined;
    var b: std.ArrayListUnmanaged(u8) = .initBuffer(&scratch);
    // All RIP-relative instructions have fixed width, independent of their targets.
    try entry(&b, .failing, try pe.Layout.init(1, 0), len, code);
    const layout = try pe.Layout.init(b.items.len, data.len);
    b.clearRetainingCapacity();
    try entry(&b, .failing, layout, len, code);
    return pe.emitPe32Plus(a, b.items, data, 0);
}

pub fn emitHelloWorldWin64(allocator: Allocator, message: []const u8) ![]u8 {
    return executable(allocator, message, 0);
}

pub fn emitExitCodeWin64(allocator: Allocator, exit_code: u32) ![]u8 {
    return executable(allocator, null, exit_code);
}
