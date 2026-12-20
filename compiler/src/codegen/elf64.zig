//! Static Linux x86-64 images. Only the headers, text and literal bytes
//! belong to the RX mapping. Section metadata follows the mapped file range.
const std = @import("std");
const Allocator = std.mem.Allocator;
const x86_64 = @import("x86_64.zig");
const ssa = @import("../ir/ssa.zig");

pub const BASE_VADDR: u64 = 0x400000;
pub const ENTRY_VADDR: u64 = BASE_VADDR + start;
pub const EM_X86_64: u16 = 62;
pub const ET_EXEC: u16 = 2;
pub const PT_LOAD: u32 = 1;
pub const PF_X: u32 = 1;
pub const PF_W: u32 = 2;
pub const PF_R: u32 = 4;
pub const SYS_WRITE: u32 = 1;
pub const SYS_EXIT_GROUP: u32 = 231;
pub const Elf64Error = error{ EmptyImage, InvalidEntryFn, ImageTooLarge, OutOfMemory };
pub const Elf64Info = struct { entry: u64, phnum: u16, shnum: u16, text_offset: u64, text_size: u64, wx_clean: bool };

const start = 64 + 56;
const names = "\x00.text\x00.rodata\x00.shstrtab\x00";
const ident = "\x7fELF\x02\x01\x01" ++ "\x00\x00\x00\x00\x00\x00\x00\x00\x00";

fn put(comptime T: type, bytes: []u8, at: usize, value: T) void {
    std.mem.writeInt(T, bytes[at..][0..@sizeOf(T)], value, .little);
}

fn get(comptime T: type, bytes: []const u8, at: usize) T {
    return std.mem.readInt(T, bytes[at..][0..@sizeOf(T)], .little);
}

fn section(buf: []u8, name: u32, flags: u64, offset: usize, size: usize) void {
    put(u32, buf, 0, name);
    put(u32, buf, 4, if (flags == 0) 3 else 1); // STRTAB or PROGBITS
    put(u64, buf, 8, flags);
    if (flags != 0) put(u64, buf, 16, BASE_VADDR + offset);
    put(u64, buf, 24, offset);
    put(u64, buf, 32, size);
    put(u64, buf, 48, 1);
}

fn sections(table: []u8, text_end: usize, end: usize) void {
    section(table[64..], 1, 6, start, text_end - start);
    if (text_end != end) section(table[128..], 7, 2, text_end, end - text_end);
    section(table[table.len - 64 ..], 15, 0, end, names.len);
}

fn image(allocator: Allocator, prefix: []const u8, payload: []const u8, code_len: usize) Elf64Error![]u8 {
    if (payload.len > std.math.maxInt(u32) - 512 or code_len > payload.len) return error.ImageTooLarge;
    const end = start + prefix.len + payload.len;
    const text_end = start + prefix.len + code_len;
    const shoff = std.mem.alignForward(usize, end + names.len, 8);
    const count: u16 = if (text_end == end) 3 else 4;
    const buf = try allocator.alloc(u8, shoff + 64 * count);
    @memset(buf, 0);
    @memcpy(buf[0..16], ident);
    put(u16, buf, 16, ET_EXEC);
    put(u16, buf, 18, EM_X86_64);
    put(u32, buf, 20, 1);
    put(u64, buf, 24, ENTRY_VADDR);
    put(u64, buf, 32, 64);
    put(u64, buf, 40, shoff);
    put(u16, buf, 52, 64);
    put(u16, buf, 54, 56);
    put(u16, buf, 56, 1);
    put(u16, buf, 58, 64);
    put(u16, buf, 60, count);
    put(u16, buf, 62, count - 1);

    put(u32, buf, 64, PT_LOAD);
    put(u32, buf, 68, PF_R | PF_X);
    put(u64, buf, 80, BASE_VADDR);
    put(u64, buf, 88, BASE_VADDR);
    put(u64, buf, 96, end);
    put(u64, buf, 104, end);
    put(u64, buf, 112, 0x1000);

    @memcpy(buf[start..][0..prefix.len], prefix);
    @memcpy(buf[start + prefix.len .. end], payload);
    @memcpy(buf[end..][0..names.len], names);
    sections(buf[shoff..], text_end, end);
    return buf;
}

pub fn emitExecutable(allocator: Allocator, compiled: *const x86_64.CompiledModule, entry_fn: ssa.FnId) Elf64Error![]u8 {
    const payload = compiled.asBytes();
    if (payload.len == 0 or compiled.code_len == 0) return error.EmptyImage;
    if (entry_fn >= compiled.fn_byte_offsets.items.len) return error.InvalidEntryFn;
    const offset = compiled.fn_byte_offsets.items[entry_fn];
    if (offset >= compiled.code_len) return error.InvalidEntryFn;
    var stub = [_]u8{ 0xe8, 0, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 0, 0, 0, 0, 0x0f, 0x05, 0x90 };
    const delta = @as(u64, offset) + stub.len - 5;
    put(i32, &stub, 1, std.math.cast(i32, delta) orelse return error.ImageTooLarge);
    put(u32, &stub, 9, SYS_EXIT_GROUP);
    return image(allocator, &stub, payload, compiled.code_len);
}

pub fn emitWriteAndExitExecutable(allocator: Allocator, msg: []const u8, exit_code: u8) Elf64Error![]u8 {
    var code = [_]u8{
        0xb8, 0, 0, 0, 0, // mov eax, SYS_write
        0xbf, 1, 0, 0, 0, // mov edi, stdout
        0x48, 0x8d, 0x35, 0, 0, 0, 0, // lea rsi, [rip + msg]
        0xba, 0,    0,    0,         0, // mov edx, len
        0x0f, 0x05, 0xbf, exit_code, 0,
        0,    0,    0xb8, 0,         0,
        0,    0,    0x0f, 0x05,
    };
    put(u32, &code, 1, SYS_WRITE);
    put(i32, &code, 13, code.len - 17);
    put(u32, &code, 18, std.math.cast(u32, msg.len) orelse return error.ImageTooLarge);
    put(u32, &code, 30, SYS_EXIT_GROUP);
    return image(allocator, &code, msg, 0);
}

/// Validate the single-segment layout emitted above. Reject extra program
/// headers so a second load cannot alias the executable mapping as writable.
pub fn validateElf64(bytes: []const u8) !Elf64Info {
    if (bytes.len < start or !std.mem.eql(u8, bytes[0..16], ident) or
        get(u16, bytes, 16) != ET_EXEC or get(u16, bytes, 18) != EM_X86_64 or
        get(u32, bytes, 20) != 1 or get(u64, bytes, 24) != ENTRY_VADDR or
        get(u64, bytes, 32) != 64 or get(u16, bytes, 52) != 64 or
        get(u16, bytes, 54) != 56 or get(u16, bytes, 56) != 1 or
        get(u16, bytes, 58) != 64) return error.InvalidHeader;
    const end = get(u64, bytes, 96);
    if (get(u32, bytes, 64) != PT_LOAD or get(u32, bytes, 68) != (PF_R | PF_X) or
        get(u64, bytes, 72) != 0 or get(u64, bytes, 80) != BASE_VADDR or
        get(u64, bytes, 88) != BASE_VADDR or end <= start or end > bytes.len or
        get(u64, bytes, 104) != end or get(u64, bytes, 112) != 4096) return error.InvalidSegment;

    const count = get(u16, bytes, 60);
    const shoff = get(u64, bytes, 40);
    if ((count != 3 and count != 4) or get(u16, bytes, 62) != count - 1 or
        shoff > bytes.len or shoff < end or shoff % 8 != 0 or
        bytes.len - shoff != 64 * count or shoff - end < names.len or shoff - end >= names.len + 8)
        return error.InvalidSections;
    if (!std.mem.eql(u8, bytes[@intCast(end)..][0..names.len], names)) return error.InvalidSections;
    const table = bytes[@intCast(shoff)..];
    const size = get(u64, table, 64 + 32);
    if (size == 0 or size > end - start or (size == end - start) != (count == 3)) return error.InvalidSections;

    // Compare every field, including ranges, section types, flags and name indices.
    var expected = std.mem.zeroes([4 * 64]u8);
    const text_end: usize = @intCast(start + size);
    sections(expected[0..table.len], text_end, @intCast(end));
    if (!std.mem.eql(u8, table, expected[0..table.len])) return error.InvalidSections;
    return .{ .entry = ENTRY_VADDR, .phnum = 1, .shnum = count, .text_offset = start, .text_size = size, .wx_clean = true };
}
