const std = @import("std");
const Allocator = std.mem.Allocator;
const x86_64 = @import("x86_64.zig");
const thread_site = @import("x86_64/module.zig").thread_site;
const ssa = @import("../ir/ssa/mod.zig");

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
pub const Elf64Error = error{ EmptyImage, InvalidEntryFn, ImageTooLarge, OutOfMemory, UnresolvedGlobal, UnresolvedImport };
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
    if (compiled.global_patches.items.len != 0) return error.UnresolvedGlobal;
    if (compiled.extern_patches.items.len != 0) return error.UnresolvedImport;
    const payload = compiled.asBytes();
    if (payload.len == 0 or compiled.code_len == 0) return error.EmptyImage;
    if (entry_fn >= compiled.fn_byte_offsets.items.len) return error.InvalidEntryFn;
    const offset = compiled.fn_byte_offsets.items[entry_fn];
    if (offset >= compiled.code_len) return error.InvalidEntryFn;
    return image(allocator, &try callAndExit(offset), payload, compiled.code_len);
}

/// Calls the function at `offset` of the code right behind it, and ends the process with its result.
fn callAndExit(offset: u32) error{ImageTooLarge}![16]u8 {
    var stub = [_]u8{ 0xe8, 0, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 0, 0, 0, 0, 0x0f, 0x05, 0x90 };
    const delta = @as(u64, offset) + stub.len - 5;
    put(i32, &stub, 1, std.math.cast(i32, delta) orelse return error.ImageTooLarge);
    put(u32, &stub, 9, SYS_EXIT_GROUP);
    return stub;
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

pub fn validateElf64(bytes: []const u8) !Elf64Info {
    if (bytes.len >= start and get(u16, bytes, 60) >= 5) return validateLinked(bytes);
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

/// Offset is the start of a trailing disp32. Target is a global byte
/// offset or symbol index. Calls through imports use FF 15, not E8.
pub const Patch = struct { offset: u32, target: u32 };
/// Code includes process startup and resolved internal references.
/// Literal bytes immediately follow the code.
pub const LinkInput = struct {
    code: []const u8,
    rodata: []const u8 = "",
    globals: []const u8 = "",
    entry_offset: u32 = 0,
    global_patches: []const Patch = &.{},
    extern_patches: []const Patch = &.{},
    extern_syms: []const []const u8 = &.{},
    /// In order of `at`. An image offset counts through `code` and then `rodata`.
    data_pointers: []const DataPointer = &.{},
    threads: ssa.Threads = .{},
    /// The offset is the first of the site's `x86_64.thread_site` bytes, the target a thread-local's number.
    thread_patches: []const Patch = &.{},
};
pub const DataPointer = @import("common.zig").DataPointer;
const interp = "/lib64/ld-linux-x86-64.so.2\x00";
const libs = "\x00libc.so.6\x00libpthread.so.0\x00libm.so.6\x00";
const strings = names ++ ".data\x00.interp\x00.dynstr\x00.dynsym\x00.hash\x00.rela.dyn\x00.got\x00.dynamic\x00.tdata\x00.tbss\x00.start\x00";
const limit = std.math.maxInt(i32);
fn aligned(n: usize) usize {
    return std.mem.alignForward(usize, n, 8);
}
fn program(b: []u8, t: u32, f: u32, o: usize, n: usize, a: usize) void {
    put(u32, b, 0, t);
    put(u32, b, 4, f);
    put(u64, b, 8, o);
    put(u64, b, 16, BASE_VADDR + o);
    put(u64, b, 24, BASE_VADDR + o);
    put(u64, b, 32, n);
    put(u64, b, 40, n);
    put(u64, b, 48, a);
}
fn shdr(b: []u8, comptime name: []const u8, t: u32, f: u64, o: usize, n: usize, a: usize, e: usize, link: u32, info: u32) void {
    section(b, comptime std.mem.find(u8, strings, name).?, f, o, n);
    put(u32, b, 4, t);
    put(u32, b, 40, link);
    put(u32, b, 44, info);
    put(u64, b, 48, a);
    put(u64, b, 56, e);
}
fn record(b: anytype, o: usize, v: []const u8) !void {
    if (@TypeOf(b) == []u8) @memcpy(b[o..][0..v.len], v) else if (!std.mem.eql(u8, b[o..][0..v.len], v)) return error.InvalidMetadata;
}
/// The loader copies `template` bytes, the last of the data, below each thread's pointer and clears the rest.
const Tls = struct {
    template: usize,
    size: usize,
    alignment: usize,
    /// From the start of the block to the thread pointer.
    fn below(t: Tls) usize {
        return std.mem.alignForward(usize, t.size, t.alignment);
    }
};
/// Without a loader the image makes the first thread's block itself. Then it goes to the program's entry
/// with the stack pointer and the zero in rdx that the kernel gave. A program that starts more threads
/// without a libc gives each its own block, as PT_TLS describes it.
const start_message = "no memory for the thread-locals of the first thread\n";
const start_exit = "\xbf\x02\x00\x00\x00" ++ // mov edi, stderr
    "\x48\x8d\x35\x18\x00\x00\x00" ++ // lea rsi, [rip + start_message]
    "\xba" ++ word(start_message.len) ++ "\xb8" ++ word(SYS_WRITE) ++ "\x0f\x05" ++
    "\xbf" ++ word(101) ++ "\xb8" ++ word(SYS_EXIT_GROUP) ++ "\x0f\x05";
const start_len = 88 + start_exit.len + start_message.len;
fn word(value: u32) *const [4]u8 {
    return &std.mem.toBytes(std.mem.nativeToLittle(u32, value));
}
fn startCode(l: Layout, t: Tls, entry: usize) [start_len]u8 {
    // What a thread pointer's own memory holds: its address first, the rest zeros.
    const thread_len = 64;
    var out: [start_len]u8 = undefined;
    const mapped = "\x31\xff" ++ // xor edi, edi
        "\xbe????" ++ // mov esi, length
        "\xba" ++ word(3) ++ // mov edx, READ|WRITE
        "\x41\xba" ++ word(0x22) ++ // mov r10d, PRIVATE|ANONYMOUS
        "\x49\x83\xc8\xff\x45\x31\xc9" ++ // or r8, -1; xor r9d, r9d
        "\xb8" ++ word(9) ++ "\x0f\x05" ++ // mmap
        "\x48\x85\xc0\x78\x33"; // test rax, rax; js failed
    const copied = "\x48\x89\xc7" ++ // mov rdi, rax
        "\x48\x8d\x35????" ++ // lea rsi, [rip + template]
        "\xb9????\xf3\x48\xa5" ++ // mov ecx, words; rep movsq
        "\x48\x8d\xb0????" ++ // lea rsi, [rax + below]
        "\x48\x89\x36"; // mov [rsi], rsi
    const entered = "\xbf" ++ word(0x1002) ++ // mov edi, ARCH_SET_FS
        "\xb8" ++ word(158) ++ "\x0f\x05" ++ // arch_prctl
        "\x85\xc0\x75\x07" ++ // test eax, eax; jnz failed
        "\x31\xd2\xe9????"; // xor edx, edx; jmp entry
    comptime std.debug.assert(mapped.len + copied.len + entered.len == 88);
    @memcpy(&out, mapped ++ copied ++ entered ++ start_exit ++ start_message);
    put(u32, &out, 3, @intCast(t.below() + thread_len));
    const template = l.data + l.ds - t.template;
    put(i32, &out, mapped.len + 6, @intCast(@as(i64, @intCast(template)) - @as(i64, @intCast(l.start + mapped.len + 10))));
    // Whole words: `ssa.Threads.template` says so.
    put(u32, &out, mapped.len + 11, @intCast(t.template / 8));
    put(u32, &out, mapped.len + 21, @intCast(t.below()));
    put(i32, &out, 84, @intCast(@as(i64, @intCast(l.text + entry)) - @as(i64, @intCast(l.start + 88))));
    return out;
}
const Layout = struct {
    tls: ?Tls,
    ph: u16,
    text: usize,
    ro: usize,
    ip: usize,
    /// Of `startCode`, or the end of the read-only data.
    start: usize,
    str: usize,
    sz: usize,
    sym: usize,
    hash: usize,
    rela: usize,
    rx: usize,
    data: usize,
    ds: usize,
    got: usize,
    dyn: usize,
    end: usize,
    sh: usize,
    count: u16,
    n: usize,
    len: usize,
    fn init(code: usize, r: usize, ds: usize, n: usize, sz: usize, tls: ?Tls) !Layout {
        if (code == 0) return error.EmptyImage;
        if (@max(code, r, ds, n, sz) > limit) return error.ImageTooLarge;
        const d = n != 0;
        if (tls) |t| {
            if (t.template > ds or t.template > t.size or t.template % 8 != 0 or t.size > limit - 4096 - 64) return error.UnsupportedThreadLocal;
            // The start code relies on a page being aligned enough.
            if (t.alignment == 0 or t.alignment > 4096 or !std.math.isPowerOfTwo(t.alignment)) return error.UnsupportedThreadLocal;
        }
        const ph: u16 = if (d) 4 + @as(u16, @intFromBool(tls != null)) else if (tls != null) 3 else if (ds != 0) 2 else 1;
        const text: usize = std.mem.alignForward(usize, 64 + 56 * ph, 16);
        const ro = text + code;
        const ip = ro + r;
        const str = ip + interp.len;
        const sym = aligned(str + sz);
        const hash = sym + 24 * (n + 1);
        const rela = aligned(hash + 4 * (n + 4));
        const own = !d and tls != null;
        const begin = if (own) std.mem.alignForward(usize, ip, 16) else ip;
        const rx = if (d) rela + 24 * n else if (own) begin + start_len else ip;
        const data = if (ph > 1) std.mem.alignForward(usize, rx, 4096) else rx;
        const got = aligned(data + ds);
        const dyn = got + 8 * n;
        const end = if (d) dyn + 192 else data + ds;
        const sh = aligned(end + strings.len);
        const count: u16 = if (own) 8 else if (tls != null) 14 else if (d) 12 else 5;
        const len = sh + 64 * count + 4;
        if (len > limit) return error.ImageTooLarge;
        return .{ .tls = tls, .ph = ph, .text = text, .ro = ro, .ip = ip, .start = begin, .str = str, .sz = sz, .sym = sym, .hash = hash, .rela = rela, .rx = rx, .data = data, .ds = ds, .got = got, .dyn = dyn, .end = end, .sh = sh, .count = count, .n = n, .len = len };
    }
};
// Generate or compare the same canonical headers and loader records.
fn metadata(b: anytype, l: Layout, entry: usize) !void {
    var h = std.mem.zeroes([352]u8);
    @memcpy(h[0..16], ident);
    put(u16, &h, 16, ET_EXEC);
    put(u16, &h, 18, EM_X86_64);
    put(u32, &h, 20, 1);
    put(u64, &h, 24, BASE_VADDR + if (l.count == 8) l.start else l.text + entry);
    put(u64, &h, 32, 64);
    put(u64, &h, 40, l.sh);
    put(u16, &h, 52, 64);
    put(u16, &h, 54, 56);
    put(u16, &h, 56, l.ph);
    put(u16, &h, 58, 64);
    put(u16, &h, 60, l.count);
    put(u16, &h, 62, l.count - 1);
    const load: usize = if (l.n != 0) 120 else 64;
    if (l.n != 0) program(h[64..], 3, PF_R, l.ip, interp.len, 1);
    program(h[load..], PT_LOAD, 5, 0, l.rx, 4096);
    if (l.ph > 1) program(h[load + 56 ..], PT_LOAD, 6, l.data, l.end - l.data, 4096);
    if (l.n != 0) program(h[232..], 2, 6, l.dyn, 192, 8);
    const template = if (l.tls) |t| t.template else 0;
    const tdata = l.data + l.ds - template;
    if (l.tls) |t| {
        const at = 64 + 56 * @as(usize, l.ph - 1);
        program(h[at..], 7, PF_R, tdata, template, t.alignment);
        put(u64, &h, at + 40, t.size);
    }
    try record(b, 0, h[0..l.text]);
    var s = std.mem.zeroes([896]u8);
    shdr(s[64..], ".text", 1, 6, l.text, l.ro - l.text, 16, 0, 0, 0);
    shdr(s[128..], ".rodata", 1, 2, l.ro, l.ip - l.ro, 1, 0, 0, 0);
    shdr(s[192..], ".data", 1, 3, l.data, l.ds - template, 1, 0, 0, 0);
    shdr(s[64 * (l.count - 1) ..], ".shstrtab", 3, 0, l.end, strings.len, 1, 0, 0, 0);
    if (l.n != 0) {
        shdr(s[256..], ".interp", 1, 2, l.ip, interp.len, 1, 0, 0, 0);
        shdr(s[320..], ".dynstr", 3, 2, l.str, l.sz, 1, 0, 0, 0);
        shdr(s[384..], ".dynsym", 11, 2, l.sym, l.hash - l.sym, 8, 24, 5, 1);
        shdr(s[448..], ".hash", 5, 2, l.hash, 4 * (l.n + 4), 4, 4, 6, 0);
        shdr(s[512..], ".rela.dyn", 4, 2, l.rela, 24 * l.n, 8, 24, 6, 9);
        shdr(s[576..], ".got", 1, 3, l.got, 8 * l.n, 8, 8, 0, 0);
        shdr(s[640..], ".dynamic", 6, 3, l.dyn, 192, 8, 16, 5, 0);
        try dynamic(b, l);
    }
    if (l.tls) |t| {
        if (l.n == 0) {
            shdr(s[256..], ".start", 1, 6, l.start, start_len, 16, 0, 0, 0);
            try record(b, l.start, &startCode(l, t, entry));
        }
        const at = 64 * @as(usize, l.count - 3);
        shdr(s[at..], ".tdata", 1, 0x403, tdata, template, t.alignment, 0, 0, 0);
        shdr(s[at + 64 ..], ".tbss", 8, 0x403, l.data + l.ds, t.size - template, 8, 0, 0, 0);
    }
    try record(b, l.end, strings);
    try record(b, l.sh, s[0 .. 64 * l.count]);
}
fn isMath(name: []const u8) bool {
    var it = std.mem.tokenizeScalar(u8, "sin cos tan asin acos atan atan2 sinh cosh tanh acosh asinh atanh exp exp2 expm1 log log2 log10 log1p pow sqrt cbrt hypot fabs ceil floor round trunc fmod remainder fma copysign frexp ldexp modf scalbn erf erfc tgamma lgamma rint nearbyint lround llround fmin fmax nextafter sincos", ' ');
    while (it.next()) |base| {
        if (std.mem.eql(u8, name, base) or (name.len == base.len + 1 and (name[base.len] == 'f' or name[base.len] == 'l') and std.mem.startsWith(u8, name, base))) return true;
    }
    return false;
}
fn dynamic(b: anytype, l: Layout) !void {
    try record(b, l.ip, interp);
    if (l.sz < libs.len) return error.InvalidStrings;
    try record(b, l.str, libs);
    try record(b, l.sym, &@as([24]u8, @splat(0)));
    // SysV hash with one bucket chaining all undefined symbols.
    var hash = std.mem.zeroes([16]u8);
    put(u32, &hash, 0, 1);
    put(u32, &hash, 4, @intCast(l.n + 1));
    put(u32, &hash, 8, 1);
    try record(b, l.hash, &hash);
    var pos: usize = libs.len;
    var pthread = false;
    var math = false;
    for (0..l.n) |i| {
        const tail = b[l.str + pos .. l.str + l.sz];
        const len = std.mem.findScalar(u8, tail, 0) orelse return error.InvalidStrings;
        if (len == 0) return error.InvalidStrings;
        const name = tail[0..len];
        pthread = pthread or std.mem.startsWith(u8, name, "pthread_") or std.mem.startsWith(u8, name, "sem_");
        math = math or isMath(name);
        var sym = std.mem.zeroes([24]u8);
        put(u32, &sym, 0, @intCast(pos));
        sym[4] = 0x10;
        try record(b, l.sym + 24 * (i + 1), &sym);
        pos += len + 1;
        var chain: [4]u8 = undefined;
        put(u32, &chain, 0, if (i + 1 == l.n) 0 else @intCast(i + 2));
        try record(b, l.hash + 16 + 4 * i, &chain);
        var rel = std.mem.zeroes([24]u8);
        put(u64, &rel, 0, BASE_VADDR + l.got + 8 * i);
        put(u64, &rel, 8, ((i + 1) << 32) | 6); // R_X86_64_GLOB_DAT
        try record(b, l.rela + 24 * i, &rel);
        try record(b, l.got + 8 * i, &@as([8]u8, @splat(0)));
    }
    if (pos != l.sz) return error.InvalidStrings;
    var tags = std.mem.zeroes([192]u8);
    const pairs = [_][2]usize{ .{ 1, 1 }, .{ 4, BASE_VADDR + l.hash }, .{ 5, BASE_VADDR + l.str }, .{ 6, BASE_VADDR + l.sym }, .{ 10, l.sz }, .{ 11, 24 }, .{ 7, BASE_VADDR + l.rela }, .{ 8, 24 * l.n }, .{ 9, 24 }, .{ 1, 11 }, .{ 1, 27 } };
    var at: usize = 0;
    for (pairs, 0..) |pair, i| {
        if ((i == 9 and !pthread) or (i == 10 and !math)) continue;
        put(u64, &tags, at, pair[0]);
        put(u64, &tags, at + 8, pair[1]);
        at += 16;
    }
    try record(b, l.dyn, &tags);
}
pub fn emitLinkedExecutable(a: Allocator, input: LinkInput) ![]u8 {
    if (input.entry_offset >= input.code.len) return error.InvalidEntryFn;
    var sz: usize = libs.len;
    for (input.extern_syms) |name| {
        if (name.len >= limit - sz) return error.ImageTooLarge;
        if ((try @import("../ir/ssa/mod.zig").Import.parse(name)).library != null) return error.UnsupportedLibrary;
        sz += name.len + 1;
    }
    const l = try Layout.init(input.code.len, input.rodata.len, input.globals.len, input.extern_syms.len, sz, if (input.threads.offsets.len == 0) null else .{
        .template = try input.threads.template(input.globals.len),
        .size = input.threads.size,
        .alignment = input.threads.alignment,
    });
    const b = try a.alloc(u8, l.len);
    errdefer a.free(b);
    @memset(b, 0);
    @memcpy(b[l.text..l.ro], input.code);
    @memcpy(b[l.ro..l.ip], input.rodata);
    @memcpy(b[l.data..][0..l.ds], input.globals);
    var pos = l.str + libs.len;
    for (input.extern_syms) |name| {
        @memcpy(b[pos..][0..name.len], name);
        pos += name.len + 1;
    }
    inline for (.{ false, true }) |ext| {
        for (if (ext) input.extern_patches else input.global_patches) |p| {
            const o = l.text + p.offset;
            if (o + 4 > l.ro or p.target >= (if (ext) l.n else l.ds)) return error.InvalidPatch;
            const target = if (ext) l.got + 8 * @as(usize, p.target) else l.data + p.target;
            put(i32, b, o, @intCast(target - (o + 4)));
        }
    }
    for (input.thread_patches) |p| {
        const offset = try input.threads.offset(p.target);
        const o = l.text + p.offset;
        if (o + thread_site > l.ro) return error.InvalidPatch;
        // An executable's block ends at the thread pointer, whose own word holds its address.
        const below = l.tls.?.below() - offset;
        const site = b[o..][0..thread_site];
        @memcpy(site[0..12], "\x64\x48\x8b\x04\x25\x00\x00\x00\x00\x48\x8d\x80"); // mov rax, fs:0; lea rax, [rax - below]
        put(i32, site, 12, -@as(i32, @intCast(below)));
        @memcpy(site[16..], "\x66\x0f\x1f\x84\x00\x00\x00\x00\x00\x90"); // nop
    }
    // The image always loads at its base, so the addresses are final.
    for (input.data_pointers) |p| {
        const base, const size, const offset = switch (p.target) {
            .image => |offset| .{ l.text, l.ip - l.text, offset },
            .global => |offset| .{ l.data, l.ds, offset },
        };
        if (@as(u64, p.at) + 8 > l.ds or offset > size) return error.InvalidPatch;
        put(u64, b, l.data + p.at, BASE_VADDR + base + offset);
    }
    try metadata(b, l, input.entry_offset);
    // Unmapped trailer covers opaque payload and variable fields too.
    put(u32, b, l.len - 4, std.hash.Crc32.hash(b[0 .. l.len - 4]));
    return b;
}
fn validateLinked(b: []const u8) !Elf64Info {
    const count = get(u16, b, 60);
    const sh = get(u64, b, 40);
    if ((count != 5 and count != 8 and count != 12 and count != 14) or sh > b.len or b.len - sh != 64 * count + 4) return error.InvalidSections;
    const s = b[sh..];
    const code = get(u64, s, 96);
    const linked = count >= 12;
    const n = if (linked) get(u64, s, 544) / 24 else 0;
    var data = get(u64, s, 224);
    var tls: ?Tls = null;
    if (count == 8 or count == 14) {
        const at = 64 * @as(usize, count - 3);
        const template = get(u64, s, at + 32);
        const zeros = get(u64, s, at + 96);
        if (@max(data, template, zeros) > limit) return error.InvalidSections;
        data += template;
        tls = .{ .template = template, .size = template + zeros, .alignment = get(u64, s, at + 48) };
    }
    const l = try Layout.init(code, get(u64, s, 160), data, n, if (linked) get(u64, s, 352) else 0, tls);
    if (l.len != b.len or l.count != count) return error.InvalidHeader;
    const entry = get(u64, b, 24);
    // The start code's last jump names the program's own entry.
    const program_entry = if (count == 8) @as(u64, @intCast(BASE_VADDR + l.start + 88)) +% @as(u64, @bitCast(@as(i64, get(i32, b, l.start + 84)))) else entry;
    if (program_entry < BASE_VADDR + l.text or program_entry >= BASE_VADDR + l.ro) return error.InvalidHeader;
    try metadata(b, l, program_entry - BASE_VADDR - l.text);
    if (get(u32, b, b.len - 4) != std.hash.Crc32.hash(b[0 .. b.len - 4])) return error.InvalidChecksum;
    return .{ .entry = entry, .phnum = l.ph, .shnum = count, .text_offset = l.text, .text_size = code, .wx_clean = true };
}

test "fast.linked ELF64 static and writable globals" {
    const a = std.testing.allocator;
    for ([_][]const u8{ "", "abcd" }, 1..) |data, num| {
        const b = try emitLinkedExecutable(a, .{ .code = "\xc3\x48\x8d\x05\x00\x00\x00\x00\xc3", .entry_offset = 1, .rodata = "lit", .globals = data, .global_patches = if (num == 2) &.{.{ .offset = 4, .target = 1 }} else &.{} });
        defer a.free(b);
        const info = try validateElf64(b);
        try std.testing.expectEqual(num, info.phnum);
        try std.testing.expectEqual(BASE_VADDR + info.text_offset + 1, info.entry);
        try std.testing.expectEqualStrings("lit", b[info.text_offset + 9 ..][0..3]);
        if (num == 2) {
            try std.testing.expectEqual(4097, info.text_offset + 8 + get(u32, b, info.text_offset + 4));
            try std.testing.expectEqualStrings(data, b[4096..4100]);
        }
    }
}

test "fast.linked ELF64 data holds the addresses of functions, literals and globals" {
    const a = std.testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    for (0..2) |i| {
        var b = try ssa.SsaBuilder.init(a, "node", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.constU64(i));
        var finished = try b.finish();
        errdefer finished.deinit(a);
        _ = try m.addFunction(a, finished);
    }
    const text = try m.addAlignedRodata(a, "literal", 1);
    const at = try m.addGlobal(a, &@as([24]u8, @splat(0)), 8);
    try m.addDataPointer(a, .{ .at = at, .target = .{ .function = 1 } });
    try m.addDataPointer(a, .{ .at = at + 8, .target = .{ .rodata = text + 3 } });
    try m.addDataPointer(a, .{ .at = at + 16, .target = .{ .global = at + 8 } });
    var c = try x86_64.compileModule(a, &m, .native);
    defer c.deinit(a);
    var input: LinkInput = .{ .code = c.bytes.items[0..c.code_len], .rodata = c.bytes.items[c.code_len..], .globals = c.globals, .data_pointers = c.data_pointers };
    const b = try emitLinkedExecutable(a, input);
    defer a.free(b);
    const info = try validateElf64(b);
    const data = 4096;
    try std.testing.expectEqual(BASE_VADDR + info.text_offset + c.fn_byte_offsets.items[1], get(u64, b, data + at));
    try std.testing.expectEqualStrings("eral", b[get(u64, b, data + at + 8) - BASE_VADDR ..][0..4]);
    try std.testing.expectEqual(BASE_VADDR + data + at + 8, get(u64, b, data + at + 16));
    for ([_]DataPointer{
        .{ .at = @intCast(c.globals.len - 7), .target = .{ .image = 0 } },
        .{ .at = at, .target = .{ .image = @intCast(c.bytes.items.len + 1) } },
        .{ .at = at, .target = .{ .global = @intCast(c.globals.len + 1) } },
    }) |wrong| {
        input.data_pointers = &.{wrong};
        try std.testing.expectError(error.InvalidPatch, emitLinkedExecutable(a, input));
    }
}

test "fast.linked ELF64 dynamic GOT and loader metadata" {
    const a = std.testing.allocator;
    const b = try emitLinkedExecutable(a, .{ .code = "\xc3\x31\xff\xff\x15\x00\x00\x00\x00", .entry_offset = 1, .globals = "abc", .extern_syms = &.{ "sin", "exit", "pthread_self" }, .extern_patches = &.{.{ .offset = 5, .target = 1 }} });
    defer a.free(b);
    const info = try validateElf64(b);
    try std.testing.expectEqual(4, info.phnum);
    const rela = get(u64, b, get(u64, b, 40) + 512 + 24);
    const dyn = get(u64, b, 240);
    try std.testing.expectEqual(BASE_VADDR + info.text_offset + 9 + get(u32, b, info.text_offset + 5), get(u64, b, rela + 24));
    try std.testing.expectEqual(0x200000006, get(u64, b, rela + 32));
    for ([_]usize{ 0, 9, 10 }, [_][]const u8{ "libc.so.6", "libpthread.so.0", "libm.so.6" }) |i, name| {
        try std.testing.expectEqual(1, get(u64, b, dyn + 16 * i));
        const off = get(u64, b, dyn + 40) - BASE_VADDR + get(u64, b, dyn + 16 * i + 8);
        try std.testing.expectEqualStrings(name, std.mem.sliceTo(b[off..], 0));
    }
    for ([_]usize{ 24, 64, 224, 232, info.text_offset + 9, dyn, dyn + 24, rela, rela + 8, 4096, b.len - 1 }) |off| {
        b[off] ^= 1;
        defer b[off] ^= 1;
        if (validateElf64(b)) |_| return error.AcceptedCorruption else |_| {}
    }
    try std.testing.expectError(error.InvalidPatch, emitLinkedExecutable(a, .{ .code = "abcd", .extern_patches = &.{.{ .offset = 0, .target = 0 }} }));
    try std.testing.expectError(error.UnsupportedLibrary, emitLinkedExecutable(a, .{ .code = "abcd", .extern_syms = &.{"libz.so!crc32"} }));
}

test "fast.linked ELF64 libc only with internal call and no globals" {
    const a = std.testing.allocator;
    // helper returns 42, startup calls helper then exit(42).
    const code = "\xb8\x2a\x00\x00\x00\xc3\xe8\xf5\xff\xff\xff\x89\xc7\xff\x15\x00\x00\x00\x00";
    const b = try emitLinkedExecutable(a, .{
        .code = code,
        .entry_offset = 6,
        .extern_syms = &.{"exit"},
        .extern_patches = &.{.{ .offset = 15, .target = 0 }},
    });
    defer a.free(b);
    const info = try validateElf64(b);
    const dyn = get(u64, b, 240);
    try std.testing.expectEqual(1, get(u64, b, dyn));
    try std.testing.expectEqual(0, get(u64, b, dyn + 9 * 16));
    try std.testing.expectEqual(4096, info.text_offset + code.len + get(u32, b, info.text_offset + 15));
    for (0..b.len) |end| {
        if (validateElf64(b[0..end])) |_| return error.AcceptedTruncation else |_| {}
    }
}

// strip retains the bytes described by allocated sections. Read these with
// an independent parser since the validator shares the writer's layout.
fn expectAllocated(bytes: []const u8, expected: []const u8) !void {
    const elf = std.elf;
    var reader = std.Io.Reader.fixed(bytes);
    const header = try elf.Header.read(&reader);
    var sections_it = header.iterateSectionHeadersBuffer(bytes);
    sections_it.index = header.shstrndx;
    const strings_hdr = (try sections_it.next()).?;
    const table = bytes[strings_hdr.sh_offset..][0..strings_hdr.sh_size];
    sections_it.index = 1;
    var wanted = std.mem.tokenizeScalar(u8, expected, ' ');
    while (try sections_it.next()) |s| {
        if (s.sh_type == elf.SHT_STRTAB and s.sh_offset == strings_hdr.sh_offset) continue;
        const name = std.mem.sliceTo(table[s.sh_name..], 0);
        try std.testing.expectEqualStrings(wanted.next() orelse return error.ExtraSection, name);
        try std.testing.expect(s.sh_flags & elf.SHF_ALLOC != 0);
        try std.testing.expect(s.sh_size != 0);
        try std.testing.expectEqual(0, s.sh_addr % s.sh_addralign);
        var segments = header.iterateProgramHeadersBuffer(bytes);
        var mapped = false;
        var dynamic_segment = false;
        while (try segments.next()) |p| {
            if (p.type == .DYNAMIC and s.sh_addr == p.vaddr and s.sh_size == p.filesz and s.sh_offset == p.offset)
                dynamic_segment = true;
            if (p.type != .LOAD or s.sh_offset < p.offset or s.sh_offset + s.sh_size > p.offset + p.filesz) continue;
            try std.testing.expectEqual(p.vaddr + (s.sh_offset - p.offset), s.sh_addr);
            try std.testing.expectEqual(p.flags.W, s.sh_flags & elf.SHF_WRITE != 0);
            if (std.mem.eql(u8, name, ".text")) {
                try std.testing.expect(p.flags.X and s.sh_flags & elf.SHF_EXECINSTR != 0);
                try std.testing.expect(header.entry >= s.sh_addr and header.entry < s.sh_addr + s.sh_size);
            }
            mapped = true;
        }
        try std.testing.expect(mapped);
        if (std.mem.eql(u8, name, ".dynamic"))
            try std.testing.expect(dynamic_segment and s.sh_type == elf.SHT_DYNAMIC);
    }
    try std.testing.expect(wanted.next() == null);
}

test "rust.code ELF allocated sections cover executable and dynamic loader payloads" {
    const mono = @import("../rust/mono/mod.zig");
    const prefix = mono.fixture[0..comptime std.mem.indexOf(u8, mono.fixture, "fn leaf").?];
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var product: mono.Product = .{};
    try @import("../rust/compile.zig").single(a, prefix ++ "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { 37 }", null, &product);
    var compiled = try x86_64.compileModule(a, &product.module, .native);
    const plain = try emitExecutable(a, &compiled, 0);
    const info = try validateElf64(plain);
    const code = plain[info.text_offset..][0..info.text_size];
    const rows = [_]struct { bytes: []const u8, allocated: []const u8 }{
        .{ .bytes = plain, .allocated = ".text" },
        .{ .bytes = try emitWriteAndExitExecutable(a, "hello", 0), .allocated = ".text .rodata" },
        .{ .bytes = try emitLinkedExecutable(a, .{ .code = code, .rodata = "msg", .globals = "data" }), .allocated = ".text .rodata .data" },
        .{ .bytes = try emitLinkedExecutable(a, .{ .code = code, .rodata = "msg", .globals = "data", .extern_syms = &.{"exit"} }), .allocated = ".text .rodata .data .interp .dynstr .dynsym .hash .rela.dyn .got .dynamic" },
    };
    for (rows) |row| try expectAllocated(row.bytes, row.allocated);
    try compiled.global_patches.append(a, .{ .word_idx = 0, .target = .{ .global = 0 }, .rd = 0 });
    try std.testing.expectError(error.UnresolvedGlobal, emitExecutable(a, &compiled, 0));
    compiled.global_patches.clearRetainingCapacity();
    try compiled.extern_patches.append(a, .{ .word_idx = 0, .sym_id = 0, .rd = 0 });
    try std.testing.expectError(error.UnresolvedImport, emitExecutable(a, &compiled, 0));
}

test "rust.code Linux x86 entry passes the compiled return value to exit_group" {
    const mono = @import("../rust/mono/mod.zig");
    const prefix = mono.fixture[0..comptime std.mem.indexOf(u8, mono.fixture, "fn leaf").?];
    const entry = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { status() }";
    const rows = [_]struct { []const u8, i32 }{
        .{ "fn status()->i32 { 0 }", 0 },
        .{ "fn status()->i32 { 7 }", 7 },
        .{ "fn status()->i32 { let mut i=0; let mut n=0; while i<10 {i=i+1; n=n+i;} n }", 55 },
    };
    for (rows) |row| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{};
        try @import("../rust/compile.zig").single(a, try std.mem.concat(a, u8, &.{ prefix, row[0], entry }), null, &product);
        const compiled = try x86_64.compileModule(a, &product.module, .native);
        const bytes = try emitExecutable(a, &compiled, 0);
        const info = try validateElf64(bytes);
        const stub = bytes[info.text_offset..][0..16];
        try std.testing.expectEqual(@as(u8, 0xe8), stub[0]);
        try std.testing.expectEqual(16 + compiled.fn_byte_offsets.items[0], 5 + get(u32, stub, 1));
        try std.testing.expectEqualSlices(u8, "\x48\x89\xc7\xb8\xe7\x00\x00\x00\x0f\x05", stub[5..15]);
        const payload = compiled.asBytes();
        try std.testing.expectEqualSlices(u8, payload, bytes[info.text_offset + 16 ..][0..payload.len]);
        if (comptime @import("builtin").cpu.arch == .x86_64 and @import("builtin").os.tag != .windows) {
            var jit = try @import("jit.zig").JitArena.load(a, &compiled);
            defer jit.deinit();
            const run = try jit.getFn(*const fn () callconv(.c) i32, 0);
            try std.testing.expectEqual(row[1], run());
        }
    }
}

test "linked ELF and PE thread locals" {
    const a = std.testing.allocator;
    const pe = @import("pe_coff.zig");
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const shared = try m.addGlobal(a, &@as([16]u8, @splat(9)), 8);
    try m.placeThreads(a, &.{
        .{ .bytes = &@as([40]u8, @splat(0)), .alignment = 64 },
        .{ .bytes = &@as([16]u8, @splat(0)), .alignment = 8, .linked = true },
        .{ .bytes = "\x07", .alignment = 1 },
    });
    const block = m.threads;
    try std.testing.expectEqualSlices(u32, &.{ 64, 0, 16 }, block.offsets);
    try m.addDataPointer(a, .{ .at = shared, .target = .{ .global = shared + 8 } });
    try m.addDataPointer(a, .{ .at = block.at + 8, .target = .{ .global = shared } });
    for ([_]x86_64.CodegenMode{ .native, .native_win64 }) |mode| {
        var b = try ssa.SsaBuilder.init(a, "main", &.{}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        try b.ret(try b.add(try b.load64(try b.threadAddr(0), 0), try b.load64(try b.threadAddr(2), 0)));
        var one: ssa.Module = .{};
        defer one.deinit(a);
        _ = try one.addFunction(a, try b.finish());
        var c = try x86_64.compileModule(a, &one, mode);
        defer c.deinit(a);
        const pointers = try a.alloc(DataPointer, m.data_pointers.items.len);
        defer a.free(pointers);
        for (pointers, m.data_pointers.items) |*to, p| to.* = .{ .at = p.at, .target = .{ .global = p.target.global } };
        var patches: [2]Patch = undefined;
        try std.testing.expectEqual(2, c.global_patches.items.len);
        for (&patches, c.global_patches.items) |*to, p| to.* = .{ .offset = p.word_idx, .target = p.target.thread };
        var input: LinkInput = .{ .code = c.asBytes(), .globals = m.globals.items, .data_pointers = pointers, .threads = block, .thread_patches = &patches, .extern_syms = &.{"exit"} };
        const image_bytes = if (mode == .native) try emitLinkedExecutable(a, input) else try pe.emitLinkedPe(a, input);
        defer a.free(image_bytes);
        if (mode == .native) {
            const info = try validateElf64(image_bytes);
            try std.testing.expectEqual(5, info.phnum);
            const h = image_bytes[288..];
            for ([_]u64{ 4096 + block.at, 24, 104, 64 }, [_]usize{ 8, 32, 40, 48 }) |want, at| try std.testing.expectEqual(want, get(u64, h, at));
            try std.testing.expectEqual(7, get(u32, h, 0));
            try std.testing.expectEqual(BASE_VADDR + 4096 + shared, get(u64, image_bytes, 4096 + block.at + 8));
            // The block of 104 bytes ends 128 below the thread pointer's own word, for the alignment.
            for (patches, [_]i32{ 64 - 128, 16 - 128 }) |p, below| {
                const site = image_bytes[info.text_offset + p.offset ..];
                try std.testing.expectEqualStrings("\x64\x48\x8b\x04\x25\x00\x00\x00\x00\x48\x8d\x80", site[0..12]);
                try std.testing.expectEqual(below, @as(i32, @bitCast(get(u32, site, 12))));
            }
        } else {
            const info = try pe.verifyPe32Plus(image_bytes);
            const optional = pe.PE_HEADER_OFFSET + 24;
            const data = get(u32, image_bytes, optional + 240 + 100);
            const rva = get(u32, image_bytes, optional + 184);
            try std.testing.expectEqual(info.data_rva + block.at, rva);
            const directory = image_bytes[data + block.at ..];
            const start_at = pe.DEFAULT_IMAGE_BASE + rva + 64;
            for ([_]u64{ start_at, start_at + 104, pe.DEFAULT_IMAGE_BASE + rva + 40, 0, 7 << 52 }, 0..) |want, k| try std.testing.expectEqual(want, get(u64, directory, 8 * k));
            try std.testing.expectEqual(pe.DEFAULT_IMAGE_BASE + info.data_rva + shared, get(u64, directory, 64 + 8));
            try std.testing.expectEqual(7, directory[64 + 16]);
            const text = get(u32, image_bytes, optional + 240 + 20);
            for (patches, [_]u32{ 64, 16 }) |p, offset| {
                const site = image_bytes[text + p.offset ..];
                try std.testing.expectEqual(rva + 40, info.text_rva + p.offset + 15 + get(u32, site, 11));
                try std.testing.expectEqual(offset, get(u32, site, 22));
            }
            for ([_]usize{ optional + 184, data + block.at, data + block.at + 16, data + block.at + 24, data + block.at + 38 }) |at| {
                image_bytes[at] ^= 8;
                defer image_bytes[at] ^= 8;
                if (pe.verifyPe32Plus(image_bytes)) |_| return error.AcceptedCorruption else |_| {}
            }
        }
        for ([_]struct { Patch, anyerror }{
            .{ .{ .offset = 0, .target = 3 }, error.InvalidThreadLocal },
            .{ .{ .offset = @intCast(c.asBytes().len - 25), .target = 0 }, error.InvalidPatch },
        }) |wrong| {
            input.thread_patches = &.{wrong[0]};
            try std.testing.expectError(wrong[1], if (mode == .native) emitLinkedExecutable(a, input) else pe.emitLinkedPe(a, input));
        }
    }
}

test "rust.code static ELF makes the block of its first thread" {
    const t = std.testing;
    const elf = std.elf;
    for ([_]u32{ 8, 64, 4096 }) |alignment| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var m: ssa.Module = .{};
        const text = try m.addAlignedRodata(a, "L", 1);
        try m.placeThreads(a, &.{
            .{ .bytes = &@as([40]u8, @splat(0)), .alignment = alignment },
            .{ .bytes = &@as([8]u8, @splat(0)), .alignment = 8, .linked = true },
            .{ .bytes = "\x07", .alignment = 1 },
        });
        try m.addDataPointer(a, .{ .at = m.threads.at + m.threads.offsets[1], .target = .{ .rodata = text } });
        // 7 + 'L' + 1 = 84. Misplaced or dirty memory changes the sum.
        var b = try ssa.SsaBuilder.init(a, "main", &.{}, .u64);
        b.switchToBlock(try b.createBlock());
        const zeros = try b.threadAddr(0);
        var sum = try b.add(try b.load64(zeros, 32), try b.bitAnd(zeros, try b.constU64(alignment - 1)));
        try b.store64(zeros, try b.constU64(1), 32);
        sum = try b.add(sum, try b.load64(zeros, 32));
        sum = try b.add(sum, try b.load8(try b.load64(try b.threadAddr(1), 0), 0));
        try b.ret(try b.add(sum, try b.load8(try b.threadAddr(2), 0)));
        const main = try m.addFunction(a, try b.finish());
        const c = try x86_64.compileModule(a, &m, .native);
        const stub = try callAndExit(c.fn_byte_offsets.items[main]);
        const pointers = try a.dupe(DataPointer, c.data_pointers);
        for (pointers) |*p| p.target.image += stub.len;
        const patches = try a.alloc(Patch, c.global_patches.items.len);
        for (patches, c.global_patches.items) |*to, p| to.* = .{ .offset = p.word_idx + @as(u32, stub.len), .target = p.target.thread };
        const bytes = try emitLinkedExecutable(a, .{
            .code = try std.mem.concat(a, u8, &.{ &stub, c.bytes.items[0..c.code_len] }),
            .rodata = c.bytes.items[c.code_len..],
            .globals = c.globals,
            .data_pointers = pointers,
            .threads = c.threads,
            .thread_patches = patches,
        });
        const info = try validateElf64(bytes);
        try t.expectEqual(3, info.phnum);
        var reader = std.Io.Reader.fixed(bytes);
        const header = try elf.Header.read(&reader);
        var segments = header.iterateProgramHeadersBuffer(bytes);
        const code_segment = (try segments.next()).?;
        try t.expect(code_segment.flags.X and header.entry >= code_segment.vaddr and header.entry + start_len <= code_segment.vaddr + code_segment.filesz);
        const data_segment = (try segments.next()).?;
        const tls = (try segments.next()).?;
        try t.expectEqual(elf.PT.TLS, tls.type);
        try t.expect(tls.vaddr % alignment == 0 and tls.@"align" == alignment and tls.memsz == c.threads.size);
        try t.expectEqual(data_segment.vaddr + data_segment.filesz, tls.vaddr + tls.filesz);
        for ([_]usize{ @intCast(header.entry - BASE_VADDR + 3), @intCast(header.entry - BASE_VADDR + 84), 176 + 48 }) |at| {
            bytes[at] ^= 1;
            defer bytes[at] ^= 1;
            if (validateElf64(bytes)) |_| return error.AcceptedCorruption else |_| {}
        }
        const host = @import("builtin");
        if (comptime host.os.tag != .linux or host.cpu.arch != .x86_64) continue;
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        try tmp.dir.writeFile(t.io, .{ .sub_path = "threads", .data = bytes, .flags = .{ .permissions = .executable_file } });
        const path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(t.io, ".", a), "threads" });
        const result = try std.process.run(a, t.io, .{ .argv = &.{path} });
        try t.expectEqualStrings("", result.stderr);
        try t.expectEqual(std.process.Child.Term{ .exited = 84 }, result.term);
    }
}
