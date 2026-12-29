//! Linux executables for both machines. Every image starts with its own code, which calls a C `main`:
//! without imports it ends the process itself, with imports it leaves that to the C library.
const std = @import("std");
const Allocator = std.mem.Allocator;
const x86_64 = @import("x86_64.zig");
const aarch64 = @import("aarch64.zig");
const enc = aarch64.enc;
const thread_site = @import("x86_64/module.zig").thread_site;
const ssa = @import("../ir/ssa/mod.zig");
const elf = std.elf;
const glibc = @import("glibc.zig");
const system_libraries = @import("../fast/system_libraries.zig");

pub const DataPointer = @import("common.zig").DataPointer;
const Tables = @import("unwind_tables.zig").Tables;
const ArrayList = std.ArrayList;
const enums = std.enums;
const math = std.math;
const mem = std.mem;
/// Where the code refers to something. On x86-64 `offset` names a trailing disp32, and the instruction of an import
/// reads its slot: 48 8B 05 or FF 15. On arm64 it names the first of the instructions that leave an address in `rd`:
/// two, and four for a thread-local. `target` is an offset in the globals, the number of an import or the number of a
/// thread-local. For a thread-local on x86-64 `offset` names the first of `thread_site` bytes. Another `part` than a
/// site names one instruction of compiled C on arm64. `more`: bytes after the start of a thread-local.
pub const Patch = struct { offset: u32, target: u32, more: u32 = 0, rd: u5 = 0, part: ssa.Machine.Ref.Part = .site };
/// Internal references are resolved. The literals follow the code at once.
pub const LinkInput = struct {
    code: []const u8,
    fields: []const ssa.Machine.Field = &.{},
    failed_field: ?*?ssa.Machine.Field.Origin = null,
    rodata: []const u8 = "",
    globals: []const u8 = "",
    globals_alignment: u32 = 1,
    /// A Windows image does not keep the names: there all of them are parts of `.data`.
    sections: []const ssa.Section = &.{},
    entry_offset: u32 = 0,
    global_patches: []const Patch = &.{},
    extern_patches: []const Patch = &.{},
    extern_syms: []const []const u8 = &.{},
    /// Files of `system_libraries` that can have an import that says no library.
    libraries: []const []const u8 = &.{},
    /// In order of `at`. An image offset counts through `code` and then `rodata`.
    data_pointers: []const DataPointer = &.{},
    threads: ssa.Threads = .{},
    thread_patches: []const Patch = &.{},
    functions: []const Function = &.{},
    /// `.eh_frame` ends `rodata`.
    unwind: Tables = .{},
    /// Loaded before the C library's, as a linker orders `-lNAME` before `-lc`. An import `name!symbol` needs its row.
    needed: []const Needed = &.{},
};
pub const Needed = @import("common.zig").Needed;
/// A name in the symbol table for a part of the code.
pub const Function = struct { name: []const u8, at: u32, len: u32 };

const base: u64 = 0x400000;
/// Bounds every distance, so that each fits a signed 32-bit displacement.
const limit = math.maxInt(i32) - (1 << 20);

pub const Machine = enum {
    x86_64,
    aarch64,

    const Facts = struct {
        number: elf.EM,
        /// The largest page that a kernel for the machine uses.
        page: u32,
        loader: []const u8,
        /// The relocation that fills a slot with the address of a symbol.
        glob_dat: u32,
        /// The relocation that writes an address and its addend.
        address: u32,
    };

    fn facts(m: Machine) Facts {
        return switch (m) {
            .x86_64 => .{
                .number = .X86_64,
                .page = 4096,
                .loader = "/lib64/ld-linux-x86-64.so.2\x00",
                .glob_dat = 6,
                .address = 1,
            },
            .aarch64 => .{
                .number = .AARCH64,
                .page = 65536,
                .loader = "/lib/ld-linux-aarch64.so.1\x00",
                .glob_dat = 1025,
                .address = 257,
            },
        };
    }
};

/// What a site needs: the address of data, the address that the loader left in a slot,
/// or the address of a thread-local, whose distance from the thread pointer is known.
const Site = enum {
    data,
    slot,
    thread,

    fn len(s: Site, m: Machine) usize {
        return switch (m) {
            .x86_64 => switch (s) {
                .data, .slot => 4,
                .thread => thread_site,
            },
            .aarch64 => switch (s) {
                .data, .slot => 8,
                .thread => 16,
            },
        };
    }

    /// `at` is the site's address. `target` is an address, or the distance from the thread pointer.
    fn write(s: Site, m: Machine, out: []u8, rd: u5, at: u64, target: i64) error{ThreadLocalsTooLarge}!void {
        switch (m) {
            .x86_64 => switch (s) {
                .data, .slot => put(i32, out, 0, @intCast(target - @as(i64, @intCast(at + 4)))),
                .thread => {
                    // mov rax, fs:0; lea rax, [rax + target]
                    @memcpy(out[0..12], "\x64\x48\x8b\x04\x25\x00\x00\x00\x00\x48\x8d\x80");
                    put(i32, out, 12, @intCast(target));
                    @memcpy(out[16..], "\x66\x0f\x1f\x84\x00\x00\x00\x00\x00\x90"); // nop
                },
            },
            .aarch64 => {
                const low: u12 = @truncate(@as(u64, @bitCast(target)));
                const words: []const u32 = switch (s) {
                    .data => &.{ page(rd, at, @intCast(target)), enc.addImm(rd, rd, low, false) },
                    .slot => &.{ page(rd, at, @intCast(target)), enc.ldr64Imm(rd, rd, low >> 3) },
                    // R_AARCH64_TLSLE_ADD_TPREL_HI12 and _LO12_NC reach 16 MiB.
                    .thread => &.{
                        mrs_tpidr | @as(u32, rd),
                        enc.addImm(rd, rd, math.cast(u12, target >> 12) orelse return error.ThreadLocalsTooLarge, true),
                        enc.addImm(rd, rd, low, false),
                        enc.NOP,
                    },
                };
                for (words, 0..) |word, i| put(u32, out, 4 * i, word);
            },
        }
    }
};

/// Null: the instruction has no room for it.
fn distance(word: u32, part: ssa.Machine.Ref.Part, value: u64) ?u32 {
    const from: u6, const width: u5, const at: u5 = switch (part) {
        .high => .{ 12, 12, 10 },
        .upper => .{ 16, 16, 5 },
        .lower => .{ 0, 16, 5 },
        .site, .page, .low => unreachable,
    };
    const mask = (@as(u32, 1) << width) - 1;
    const bits = value >> from;
    if (part != .lower and bits > mask) return null;
    return word & ~(mask << at) | (@as(u32, @truncate(bits)) & mask) << at;
}

const mrs_tpidr = 0xD53B_D040;
const msr_tpidr = 0xD51B_D040;

fn page(rd: u5, at: u64, target: u64) u32 {
    return enc.adrp(rd, @intCast(@as(i64, @intCast(target >> 12)) - @as(i64, @intCast(at >> 12))));
}

fn put(comptime T: type, bytes: []u8, at: usize, value: T) void {
    mem.writeInt(T, bytes[at..][0..@sizeOf(T)], value, .little);
}

/// The fields of a record one after the other, each of its own size.
fn record(bytes: []u8, start: usize, fields: anytype) void {
    var at = start;
    inline for (fields) |field| {
        put(@TypeOf(field), bytes, at, field);
        at += @sizeOf(@TypeOf(field));
    }
}

/// Every thread has one block, which starts as the last bytes of the globals with zeros after them.
const Tls = struct {
    template: u32,
    size: u32,
    alignment: u32,

    /// From the thread pointer to the block. The ABI says so: the block of an executable ends at
    /// the pointer on x86-64, and starts after the pointer's own two words on arm64.
    fn fromPointer(t: Tls, m: Machine) i64 {
        return switch (m) {
            .x86_64 => -@as(i64, mem.alignForward(u32, t.size, t.alignment)),
            .aarch64 => @max(16, t.alignment),
        };
    }
};

/// The code that the kernel or the loader enters. All addresses are final.
const Start = struct {
    at: u64 = base,
    main: u64 = base,
    /// The slot of `__libc_start_main`. Then a loader made the first thread's block.
    libc: ?u64 = null,
    tls: ?Tls = null,
    template: u64 = base,

    const message = "no memory for the thread-locals of the first thread\n";
    const Code = struct {
        at: u64,
        bytes: [512]u8 = undefined,
        len: usize = 0,
        entry: usize = 0,

        fn here(c: *const Code) u64 {
            return c.at + c.len;
        }

        fn add(c: *Code, v: []const u8) void {
            @memcpy(c.bytes[c.len..][0..v.len], v);
            c.len += v.len;
        }

        /// An opcode with an immediate.
        fn imm(c: *Code, op: []const u8, value: u32) void {
            c.add(op);
            put(u32, &c.bytes, c.len, value);
            c.len += 4;
        }

        /// An opcode with a displacement to `target`.
        fn rel(c: *Code, op: []const u8, target: u64) void {
            const end: i64 = @intCast(c.here() + op.len + 4);
            c.imm(op, @bitCast(@as(i32, @intCast(@as(i64, @intCast(target)) - end))));
        }

        fn words(c: *Code, list: []const u32) void {
            for (list) |w| c.imm("", w);
        }

        fn number(c: *Code, rd: u5, value: u32) void {
            c.words(&.{ enc.movz(rd, @truncate(value), 0), enc.movk(rd, @intCast(value >> 16), 1) });
        }

        fn address(c: *Code, rd: u5, target: u64) void {
            c.words(&.{ page(rd, c.here(), target), enc.addImm(rd, rd, @truncate(target), false) });
        }

        /// In instructions.
        fn distance(c: *const Code, target: u64) i64 {
            return @divExact(@as(i64, @intCast(target)) - @as(i64, @intCast(c.here())), 4);
        }
    };

    /// Its length does not depend on the addresses.
    fn code(s: Start, m: Machine) Code {
        var c: Code = .{ .at = s.at };
        const own = s.libc == null and s.tls != null;
        if (own) c.add(message ++ @as([mem.alignForward(usize, message.len, 16) - message.len]u8, @splat(0)));
        switch (m) {
            .x86_64 => s.intel(&c, own),
            .aarch64 => s.arm(&c, own),
        }
        return c;
    }

    fn intel(s: Start, c: *Code, own: bool) void {
        const syscall = "\x0f\x05";
        const write = 1;
        const mmap = 9;
        const arch_prctl = 158;
        const exit_group = 231;
        const failed = c.here();
        if (own) {
            c.imm("\xbf", 2); // mov edi, stderr
            c.rel("\x48\x8d\x35", s.at); // lea rsi, [rip + message]
            c.imm("\xba", message.len); // mov edx
            c.imm("\xb8", write); // mov eax
            c.add(syscall);
            c.imm("\xbf", 101);
            c.imm("\xb8", exit_group);
            c.add(syscall);
        }
        c.entry = c.len;
        c.add("\x31\xed"); // xor ebp, ebp
        if (s.libc) |slot| {
            c.add("\x49\x89\xd1" ++ // mov r9, rdx: what the loader wants to run at exit
                "\x5e\x48\x89\xe2" ++ // pop rsi; mov rdx, rsp: the arguments
                "\x48\x83\xe4\xf0\x50\x54" ++ // and rsp, -16; push rax; push rsp: the stack's end
                "\x45\x31\xc0\x31\xc9"); // xor r8d, r8d; xor ecx, ecx: no init and fini
            c.rel("\x48\x8d\x3d", s.main); // lea rdi, [rip + main]
            c.rel("\xff\x15", slot); // call [rip + slot]
            return c.add("\xf4"); // hlt
        }
        c.add("\x48\x89\xe3"); // mov rbx, rsp
        if (s.tls) |t| {
            const below: u32 = @intCast(-t.fromPointer(.x86_64));
            c.add("\x31\xff"); // xor edi, edi
            // The thread pointer's own memory holds its address first, then zeros.
            c.imm("\xbe", below + 64); // mov esi
            c.imm("\xba", 3); // mov edx, READ|WRITE
            c.imm("\x41\xba", 0x22); // mov r10d, PRIVATE|ANONYMOUS
            c.add("\x49\x83\xc8\xff\x45\x31\xc9"); // or r8, -1; xor r9d, r9d
            c.imm("\xb8", mmap);
            c.add(syscall ++ "\x48\x85\xc0"); // test rax, rax
            c.rel("\x0f\x88", failed); // js
            c.add("\x48\x89\xc7"); // mov rdi, rax
            c.rel("\x48\x8d\x35", s.template); // lea rsi, [rip + template]
            c.imm("\xb9", t.template / 8); // mov ecx
            c.add("\xf3\x48\xa5"); // rep movsq
            c.imm("\x48\x8d\xb0", below); // lea rsi, [rax + below]
            c.add("\x48\x89\x36"); // mov [rsi], rsi
            c.imm("\xbf", 0x1002); // mov edi, ARCH_SET_FS
            c.imm("\xb8", arch_prctl);
            c.add(syscall ++ "\x85\xc0"); // test eax, eax
            c.rel("\x0f\x85", failed); // jnz
        }
        c.add("\x48\x8b\x3b" ++ // mov rdi, [rbx]
            "\x48\x8d\x73\x08" ++ // lea rsi, [rbx + 8]
            "\x48\x8d\x54\xfe\x08"); // lea rdx, [rsi + rdi * 8 + 8]
        c.rel("\xe8", s.main);
        c.add("\x89\xc7"); // mov edi, eax
        c.imm("\xb8", exit_group);
        c.add(syscall ++ "\x0f\x0b"); // ud2
    }

    fn arm(s: Start, c: *Code, own: bool) void {
        const svc = enc.svc(0);
        const sp = 31;
        const write = 64;
        const exit_group = 94;
        const mmap = 222;
        const failed = c.here();
        if (own) {
            c.address(1, s.at);
            c.words(&.{
                enc.movz(0, 2, 0),
                enc.movz(2, message.len, 0),
                enc.movz(8, write, 0),
                svc,
                enc.movz(0, 101, 0),
                enc.movz(8, exit_group, 0),
                svc,
                enc.brk(1),
            });
        }
        c.entry = c.len;
        c.words(&.{ enc.movz(29, 0, 0), enc.movz(30, 0, 0) });
        if (s.libc) |slot| {
            c.words(&.{
                enc.movReg(5, 0), // what the loader wants to run at exit
                enc.ldr64Imm(1, sp, 0),
                enc.addImm(2, sp, 8, false),
                enc.movz(3, 0, 0), // no init and fini
                enc.movz(4, 0, 0),
                enc.addImm(6, sp, 0, false), // the stack's end
            });
            c.address(0, s.main);
            c.words(&.{ page(16, c.here(), slot), enc.ldr64Imm(16, 16, @as(u12, @truncate(slot)) >> 3) });
            return c.words(&.{ enc.blr(16), enc.brk(1) });
        }
        c.words(&.{enc.addImm(19, sp, 0, false)});
        if (s.tls) |t| {
            const above: u32 = @intCast(t.fromPointer(.aarch64));
            c.number(1, above + t.size);
            c.words(&.{
                enc.movz(0, 0, 0),
                enc.movz(2, 3, 0), // READ|WRITE
                enc.movz(3, 0x22, 0), // PRIVATE|ANONYMOUS
                enc.movn(4, 0, 0),
                enc.movz(5, 0, 0),
                enc.movz(8, mmap, 0),
                svc,
                enc.lsrImm(9, 0, 63),
            });
            c.words(&.{enc.cbnz(9, @intCast(c.distance(failed)))});
            // A page is aligned enough for the pointer.
            c.words(&.{
                msr_tpidr | 0,
                enc.addImm(0, 0, @intCast(above >> 12), true),
                enc.addImm(0, 0, @truncate(above), false),
            });
            if (t.template != 0) {
                c.address(1, s.template);
                c.number(2, t.template / 8);
                c.words(&.{
                    0xF840_8423, // ldr x3, [x1], #8
                    0xF800_8403, // str x3, [x0], #8
                    enc.subImm(2, 2, 1, false),
                    enc.cbnz(2, -3),
                });
            }
        }
        c.words(&.{
            enc.ldr64Imm(0, 19, 0),
            enc.addImm(1, 19, 8, false),
            enc.addRegLsl(2, 1, 0, 3),
            enc.addImm(2, 2, 8, false),
        });
        c.words(&.{enc.bl(@intCast(c.distance(s.main)))});
        c.words(&.{ enc.movz(8, exit_group, 0), svc, enc.brk(1) });
    }
};

/// Shared libraries by what a program imports. Every program with imports needs the first.
const Library = struct {
    file: []const u8,
    prefixes: []const []const u8 = &.{},
    /// Alone, or with the suffix of `float` or `long double`.
    names: []const u8 = "",

    fn has(l: Library, symbol: []const u8) bool {
        for (l.prefixes) |p| if (mem.startsWith(u8, symbol, p)) return true;
        var it = mem.tokenizeScalar(u8, l.names, ' ');
        while (it.next()) |name| {
            const rest = mem.cutPrefix(u8, symbol, name) orelse continue;
            if (rest.len == 0 or mem.eql(u8, rest, "f") or mem.eql(u8, rest, "l")) return true;
        }
        return false;
    }
};
const libraries = [_]Library{
    .{ .file = "libc.so.6", .prefixes = &.{""} },
    .{ .file = "libpthread.so.0", .prefixes = &.{ "pthread_", "sem_" } },
    .{
        .file = "libm.so.6",
        .names = "sin cos tan asin acos atan atan2 sinh cosh tanh acosh asinh atanh exp exp2 expm1 log log2 log10 log1p pow sqrt cbrt hypot fabs ceil floor round trunc fdim fmod remainder fma copysign frexp ldexp modf scalbn erf erfc tgamma lgamma rint nearbyint lround llround fmin fmax nextafter sincos",
    },
    .{ .file = "libgcc_s.so.1", .prefixes = &.{"_Unwind_"} },
};

/// In the order of the image and of the section headers. An empty one gets no header.
const Section = enum {
    interp,
    dynstr,
    dynsym,
    hash,
    versym,
    verneed,
    rela,
    start,
    text,
    rodata,
    eh_frame,
    eh_frame_hdr,
    tdata,
    tbss,
    got,
    dynamic,
    data,
    bss,
    strtab,
    symtab,
    shstrtab,

    const Row = struct {
        name: []const u8,
        kind: u32 = elf.SHT_PROGBITS,
        flags: u64 = elf.SHF_ALLOC,
        entry: u64 = 0,
        link: ?Section = null,
    };

    fn row(s: Section) Row {
        const write = elf.SHF_ALLOC | elf.SHF_WRITE;
        return switch (s) {
            .interp => .{ .name = ".interp" },
            .dynstr => .{ .name = ".dynstr", .kind = elf.SHT_STRTAB },
            .dynsym => .{ .name = ".dynsym", .kind = elf.SHT_DYNSYM, .entry = 24, .link = .dynstr },
            .hash => .{ .name = ".hash", .kind = elf.SHT_HASH, .entry = 4, .link = .dynsym },
            .versym => .{ .name = ".gnu.version", .kind = elf.SHT_GNU_VERSYM, .entry = 2, .link = .dynsym },
            .verneed => .{ .name = ".gnu.version_r", .kind = elf.SHT_GNU_VERNEED, .link = .dynstr },
            .rela => .{ .name = ".rela.dyn", .kind = elf.SHT_RELA, .entry = 24, .link = .dynsym },
            .start => .{ .name = ".start", .flags = elf.SHF_ALLOC | elf.SHF_EXECINSTR },
            .text => .{ .name = ".text", .flags = elf.SHF_ALLOC | elf.SHF_EXECINSTR },
            .rodata => .{ .name = ".rodata" },
            .eh_frame => .{ .name = ".eh_frame" },
            .eh_frame_hdr => .{ .name = ".eh_frame_hdr" },
            .tdata => .{ .name = ".tdata", .flags = write | elf.SHF_TLS },
            .tbss => .{ .name = ".tbss", .kind = elf.SHT_NOBITS, .flags = write | elf.SHF_TLS },
            .got => .{ .name = ".got", .flags = write, .entry = 8 },
            .dynamic => .{ .name = ".dynamic", .kind = elf.SHT_DYNAMIC, .flags = write, .entry = 16, .link = .dynstr },
            .data => .{ .name = ".data", .flags = write },
            .bss => .{ .name = ".bss", .kind = elf.SHT_NOBITS, .flags = write },
            .strtab => .{ .name = ".strtab", .kind = elf.SHT_STRTAB, .flags = 0 },
            .symtab => .{ .name = ".symtab", .kind = elf.SHT_SYMTAB, .flags = 0, .entry = 24, .link = .strtab },
            .shstrtab => .{ .name = ".shstrtab", .kind = elf.SHT_STRTAB, .flags = 0 },
        };
    }
};
const section_names = blk: {
    var out: []const u8 = "\x00";
    for (enums.values(Section)) |s| out = out ++ s.row().name ++ "\x00";
    break :blk out;
};

const Layout = struct {
    const Place = struct { at: usize = 0, len: usize = 0, alignment: usize = 1 };
    page: usize,
    places: std.EnumArray(Section, Place) = .initFill(.{}),
    /// In the file.
    end: usize,

    fn add(l: *Layout, s: Section, len: usize, alignment: usize) error{ImageTooLarge}!void {
        l.end = mem.alignForward(usize, l.end, alignment);
        l.places.set(s, .{ .at = l.end, .len = len, .alignment = alignment });
        if (s.row().kind != elf.SHT_NOBITS) l.end += len;
        if (l.end > limit) return error.ImageTooLarge;
    }

    fn at(l: *const Layout, s: Section) usize {
        return l.places.get(s).at;
    }

    /// The writable part maps the file one page further, so its first page can start with the end of the code.
    fn address(l: *const Layout, s: Section) u64 {
        const flags = s.row().flags;
        if (flags == 0) return 0;
        return base + l.at(s) + if (flags & elf.SHF_WRITE != 0) l.page else 0;
    }
};

/// How the unwinder finds the entry of a frame: by halves, among the starts of the functions that have one.
fn frameIndex(out: []u8, tables: *const Tables, at: u64, image: u64) void {
    const pcrel_sdata4 = 0x1b;
    const udata4 = 0x03;
    const datarel_sdata4 = 0x3b;
    const frames = image + tables.frames;
    const from = struct {
        fn from(base_: u64, target: u64) i32 {
            return @intCast(@as(i64, @intCast(target)) - @as(i64, @intCast(base_)));
        }
    }.from;
    record(out, 0, .{
        @as(u8, 1),           @as(u8, pcrel_sdata4),
        @as(u8, udata4),      @as(u8, datarel_sdata4),
        from(at + 4, frames), @as(u32, @intCast((out.len - 12) / 8)),
    });
    var row: usize = 12;
    for (tables.entries) |e| {
        if (e.at) |entry| {
            record(out, row, .{ from(at, image + e.function), from(at, frames + entry) });
            row += 8;
        }
    }
    std.debug.assert(row == out.len);
}

pub fn emitLinkedElf(a: Allocator, machine: Machine, input: LinkInput) ![]u8 {
    const facts = machine.facts();
    const linked = input.extern_syms.len != 0;
    if (input.entry_offset >= input.code.len) return error.InvalidEntryFn;
    for ([_]usize{
        input.code.len,     input.rodata.len, input.globals.len, input.extern_syms.len,
        input.threads.size,
    }) |n| {
        if (n > limit) return error.ImageTooLarge;
    }
    if (!ssa.Module.validGlobalAlignment(input.globals_alignment)) return error.InvalidGlobalAlignment;
    const tls: ?Tls = if (input.threads.offsets.len == 0) null else .{
        .template = try input.threads.template(input.globals.len),
        .size = input.threads.size,
        .alignment = input.threads.alignment,
    };
    // Thread-locals do not lie among the globals, only the bytes that they start from.
    const globals = input.globals[0..if (tls != null) input.threads.at else input.globals.len];
    // The kernel clears what follows the filled bytes.
    var filled = mem.trimEnd(u8, globals, "\x00").len;
    for (input.fields) |f| {
        if (f.data) {
            const end = @as(usize, f.at) + f.width();
            if (end > globals.len) return error.InvalidPatch;
            filled = @max(filled, end);
        }
    }
    var bound: usize = 0;
    for (input.data_pointers) |p| {
        const end = @as(usize, p.at) + 8;
        if (end > input.globals.len or (p.at < globals.len and end > globals.len)) return error.InvalidPatch;
        if (p.at < globals.len) filled = @max(filled, end);
        if (p.target == .external) {
            if (p.target.external.sym >= input.extern_syms.len) return error.InvalidPatch;
            bound += 1;
        }
    }

    // The header of .data covers what follows the named sections, and before them no header is needed.
    var names: ArrayList(u8) = .empty;
    defer names.deinit(a);
    try names.appendSlice(a, section_names);
    var named: u16 = 0;
    var data_skip: usize = 0;
    for (input.sections) |s| {
        if (s.len == 0) continue;
        const end = @as(usize, s.at) + s.len;
        if (!s.global or s.at < data_skip or end > globals.len) return error.InvalidSection;
        data_skip = end;
        filled = @max(filled, end);
        named = math.add(u16, named, 1) catch return error.InvalidSection;
        try names.print(a, "{s}\x00", .{s.name});
    }

    // The start code has the last import.
    const imports = if (linked) input.extern_syms.len + 1 else 0;
    var strings: ArrayList(u8) = .empty;
    defer strings.deinit(a);
    const Symbol = struct { name: u32, weak: bool, version: ?usize };
    const symbols = try a.alloc(Symbol, imports);
    defer a.free(symbols);
    var tags: ArrayList([2]u64) = .empty;
    defer tags.deinit(a);
    // The versions that the imports mean, each once, and where the two names of each are.
    const Meant = struct { version: glibc.Version, file: u32 };
    var versions: ArrayList(Meant) = .empty;
    defer versions.deinit(a);
    if (linked) {
        try strings.append(a, 0);
        // The loader binds a name to the first library in this order that has it: the symbols carry no library.
        for (input.needed, 0..) |n, i| {
            for (input.needed[0..i]) |old| {
                if (mem.eql(u8, old.soname, n.soname)) break;
            } else {
                try tags.append(a, .{ elf.DT_NEEDED, strings.items.len });
                try strings.print(a, "{s}\x00", .{n.soname});
            }
        }
        for (libraries) |library| {
            for (input.extern_syms) |s| {
                const import = try ssa.Import.parse(s);
                const name = import.symbol();
                if (!library.has(name) or
                    import.library != null and library.prefixes.len != 0 and library.prefixes[0].len != 0)
                {
                    continue;
                }
                try tags.append(a, .{ elf.DT_NEEDED, strings.items.len });
                try strings.print(a, "{s}\x00", .{library.file});
                break;
            }
        }
        var used: [system_libraries.table.len]bool = @splat(false);
        for (symbols, 0..) |*slot, i| {
            const import = try ssa.Import.parse(if (i < input.extern_syms.len)
                input.extern_syms[i]
            else
                "__libc_start_main");
            const name = import.symbol();
            const from: ?*const system_libraries.Library = if (import.library) |wanted|
                system_libraries.ofFile(wanted) orelse blk: {
                    // A library of this machine that a script or `#[link]` named, which has no row: `needed` has its
                    // file.
                    for (input.needed) |n| if (mem.eql(u8, n.name, wanted)) break :blk null;
                    return error.UnsupportedLibrary;
                }
            else
                system_libraries.owner(input.libraries, name);
            const version: ?glibc.Version = if (from) |l| blk: {
                for (&system_libraries.table, &used) |*library, *is| {
                    if (library == l) {
                        is.* = true;
                    }
                }
                break :blk if (l.meant(name)) |v| .{ .file = l.file, .name = v } else null;
            } else if (glibc.row(machine == .aarch64, name)) |row| glibc.rows[row].version else null;
            if (name.len > limit - strings.items.len) return error.ImageTooLarge;
            slot.* = .{ .name = @intCast(strings.items.len), .weak = import.weak, .version = null };
            try strings.print(a, "{s}\x00", .{name});
            const wanted = version orelse continue;
            slot.version = for (versions.items, 0..) |old, at| {
                if (mem.eql(u8, old.version.file, wanted.file) and mem.eql(u8, old.version.name, wanted.name)) break at;
            } else blk: {
                try versions.append(a, .{ .version = wanted, .file = @intCast(strings.items.len) });
                try strings.print(a, "{s}\x00{s}\x00", .{ wanted.file, wanted.name });
                break :blk versions.items.len - 1;
            };
        }
        for (system_libraries.table, used) |library, is| {
            if (is) {
                try tags.append(a, .{ elf.DT_NEEDED, strings.items.len });
                try strings.print(a, "{s}\x00", .{library.file});
            }
        }
    }

    const writable = linked or tls != null or globals.len != 0;
    const frames = math.sub(usize, input.unwind.frames, input.code.len) catch
        if (input.unwind.len != 0) return error.InvalidPatch else 0;
    const literals = if (input.unwind.len == 0) input.rodata.len else frames;
    if (literals + input.unwind.len > input.rodata.len) return error.InvalidPatch;
    var framed: usize = 0;
    for (input.unwind.entries) |e| framed += @intFromBool(e.at != null);
    const segments: usize = 2 + @as(
        usize,
        @intFromBool(input.unwind.len != 0),
    ) + 2 * @as(usize, @intFromBool(linked)) + @intFromBool(writable) + @intFromBool(tls != null);
    var l: Layout = .{ .page = facts.page, .end = 64 + 56 * segments };
    if (linked) {
        try l.add(.interp, facts.loader.len, 1);
        try l.add(.dynstr, strings.items.len, 1);
        try l.add(.dynsym, 24 * (imports + 1), 8);
        try l.add(.hash, 4 * (imports + 4), 4);
        if (versions.items.len != 0) {
            try l.add(.versym, 2 * (imports + 1), 2);
            try l.add(.verneed, 32 * versions.items.len, 8);
        }
        try l.add(.rela, 24 * (imports + bound), 8);
    }
    var start: Start = .{ .tls = tls, .libc = if (linked) base else null };
    try l.add(.start, start.code(machine).len, 16);
    // Code generators align literals from the start of the code, at most to this.
    try l.add(.text, input.code.len, ssa.Module.max_global_alignment);
    try l.add(.rodata, literals, 1);
    if (input.unwind.len != 0) {
        try l.add(.eh_frame, input.rodata.len - literals, 1);
        try l.add(.eh_frame_hdr, 12 + 8 * framed, 4);
    }
    const readable = l.end;
    if (tls) |thread_locals| {
        try l.add(.tdata, thread_locals.template, thread_locals.alignment);
        try l.add(.tbss, thread_locals.size - thread_locals.template, 1);
    }
    if (linked) {
        const fixed = 9;
        const versioned = [_][2]u64{
            .{ elf.DT_VERSYM, l.address(.versym) },
            .{ elf.DT_VERNEED, l.address(.verneed) },
            .{ elf.DT_VERNEEDNUM, versions.items.len },
        };
        if (versions.items.len != 0) try tags.appendSlice(a, &versioned);
        try l.add(.got, 8 * imports, 8);
        try l.add(.dynamic, 16 * (tags.items.len + fixed), 8);
        try tags.appendSlice(a, &[fixed][2]u64{
            .{ elf.DT_HASH, l.address(.hash) },
            .{ elf.DT_STRTAB, l.address(.dynstr) },
            .{ elf.DT_SYMTAB, l.address(.dynsym) },
            .{ elf.DT_STRSZ, strings.items.len },
            .{ elf.DT_SYMENT, 24 },
            .{ elf.DT_RELA, l.address(.rela) },
            .{ elf.DT_RELASZ, 24 * (imports + bound) },
            .{ elf.DT_RELAENT, 24 },
            .{ elf.DT_NULL, 0 },
        });
    }
    try l.add(.data, filled, input.globals_alignment);
    try l.add(.bss, globals.len - filled, 1);
    const loaded = l.end;
    if (loaded + globals.len > limit) return error.ImageTooLarge;
    if (input.functions.len != 0) {
        var text: usize = 1;
        for (input.functions) |f| {
            if (@as(u64, f.at) + f.len > input.code.len) return error.InvalidSymbol;
            text += f.name.len + 1;
        }
        try l.add(.strtab, text, 1);
        try l.add(.symtab, 24 * (input.functions.len + 1), 8);
    }
    try l.add(.shstrtab, names.items.len, 1);
    var count: u16 = 1;
    var numbers: std.EnumArray(Section, u16) = .initFill(0);
    for (enums.values(Section)) |s| {
        if (l.places.get(s).len != 0) {
            // The table of the names is the last.
            if (s == .shstrtab) count += named;
            numbers.set(s, count);
            count += 1;
        }
    }
    const table = mem.alignForward(usize, l.end, 8);

    const output = try a.alloc(u8, table + 64 * @as(usize, count));
    errdefer a.free(output);
    @memset(output, 0);
    start.at = l.address(.start);
    start.main = l.address(.text) + input.entry_offset;
    start.template = l.address(.tdata);
    if (linked) start.libc = l.address(.got) + 8 * (imports - 1);
    const code = start.code(machine);
    std.debug.assert(code.len == l.places.get(.start).len);

    output[0..16].* = "\x7fELF\x02\x01\x01".* ++ @as([9]u8, @splat(0));
    record(output, 16, .{
        @as(u16, @backingInt(elf.ET.EXEC)), @as(u16, @backingInt(facts.number)), @as(u32, 1),
        start.at + code.entry,              @as(u64, 64),                        @as(u64, table),
        @as(u32, 0),                        @as(u16, 64),                        @as(u16, 56),
        @as(u16, @intCast(segments)),       @as(u16, 64),                        count,
        count - 1,
    });
    var segment: usize = 64;
    const Segment = struct {
        kind: elf.PT,
        flags: u32,
        at: usize = 0,
        address: u64 = 0,
        file: usize = 0,
        memory: usize = 0,
        alignment: u64,
    };
    const place = struct {
        fn of(layout: *const Layout, s: Section) Segment {
            const p = layout.places.get(s);
            return .{
                .kind = .NULL,
                .flags = 4,
                .at = p.at,
                .address = layout.address(s),
                .file = p.len,
                .memory = p.len,
                .alignment = p.alignment,
            };
        }
    }.of;
    var list: [7]?Segment = @splat(null);
    if (linked) {
        list[0] = place(&l, .interp);
        list[0].?.kind = .INTERP;
        list[4] = place(&l, .dynamic);
        list[4].?.kind = .DYNAMIC;
        list[4].?.flags = 6;
    }
    list[1] = .{
        .kind = .LOAD,
        .flags = 5,
        .address = base,
        .file = readable,
        .memory = readable,
        .alignment = facts.page,
    };
    if (writable) {
        list[2] = .{
            .kind = .LOAD,
            .flags = 6,
            .at = readable,
            .address = base + readable + facts.page,
            .file = loaded - readable,
            .memory = loaded - readable + globals.len - filled,
            .alignment = facts.page,
        };
    }
    if (tls) |thread_locals| {
        list[3] = place(&l, .tdata);
        list[3].?.kind = .TLS;
        list[3].?.memory = thread_locals.size;
    }
    // Without this the loader gives every thread a stack that can run code.
    list[5] = .{ .kind = .GNU_STACK, .flags = 6, .alignment = 16 };
    if (input.unwind.len != 0) {
        list[6] = place(&l, .eh_frame_hdr);
        list[6].?.kind = .GNU_EH_FRAME;
        frameIndex(
            output[l.at(.eh_frame_hdr)..][0..l.places.get(.eh_frame_hdr).len],
            &input.unwind,
            l.address(.eh_frame_hdr),
            l.address(.text),
        );
    }
    for (list) |entry| {
        if (entry) |s| {
            record(output, segment, .{
                @as(u32, @backingInt(s.kind)), s.flags,     @as(u64, s.at),
                s.address,                     s.address,   @as(u64, s.file),
                @as(u64, s.memory),            s.alignment,
            });
            segment += 56;
        }
    }
    std.debug.assert(segment == 64 + 56 * segments);
    var name: u32 = 1;
    for (enums.values(Section)) |s| {
        const row = s.row();
        defer name += @intCast(row.name.len + 1);
        const p = l.places.get(s);
        if (p.len == 0) continue;
        const skip = if (s == .data) data_skip else 0;
        record(output, table + 64 * @as(usize, numbers.get(s)), .{
            name,                                                row.kind,
            row.flags,                                           l.address(s) + skip,
            @as(u64, p.at + skip),                               @as(u64, p.len - skip),
            @as(u32, if (row.link) |to| numbers.get(to) else 0),
            // The first symbol that is not local.
            @as(u32, switch (s) {
                .dynsym => 1,
                .verneed => @intCast(versions.items.len),
                .symtab => @intCast(input.functions.len + 1),
                else => 0,
            }),
            @as(u64, if (skip == 0) p.alignment else 1),         row.entry,
        });
    }
    var number: usize = count - 1 - named;
    for (input.sections) |s| {
        if (s.len != 0) {
            record(output, table + 64 * number, .{
                name,                                    @as(u32, elf.SHT_PROGBITS),
                @as(u64, elf.SHF_ALLOC | elf.SHF_WRITE), l.address(.data) + s.at,
                @as(u64, l.at(.data) + s.at),            @as(u64, s.len),
                @as(u64, 0),                             @as(u64, s.alignment),
                @as(u64, 0),
            });
            name += @intCast(s.name.len + 1);
            number += 1;
        }
    }

    @memcpy(output[l.at(.start)..][0..code.len], code.bytes[0..code.len]);
    const text = output[l.at(.text)..][0 .. input.code.len + input.rodata.len];
    @memcpy(text[0..input.code.len], input.code);
    @memcpy(text[input.code.len..], input.rodata);
    @memcpy(output[l.at(.data)..][0..filled], globals[0..filled]);
    if (tls) |thread_locals| @memcpy(output[l.at(.tdata)..][0..thread_locals.template], input.globals[globals.len..]);
    var text_at: usize = 1;
    for (input.functions, 1..) |f, i| {
        const STT_FUNC = 2;
        record(output, l.at(.symtab) + 24 * i, .{
            @as(u32, @intCast(text_at)), @as(u8, STT_FUNC),       @as(u8, 0),
            numbers.get(.text),          l.address(.text) + f.at, @as(u64, f.len),
        });
        @memcpy(output[l.at(.strtab) + text_at ..][0..f.name.len], f.name);
        text_at += f.name.len + 1;
    }
    @memcpy(output[l.at(.shstrtab)..][0..names.items.len], names.items);
    if (linked) {
        @memcpy(output[l.at(.interp)..][0..facts.loader.len], facts.loader);
        @memcpy(output[l.at(.dynstr)..][0..strings.items.len], strings.items);
        // One empty bucket: the image exports nothing, and the loader looks here for every symbol of every library.
        record(output, l.at(.hash), .{ @as(u32, 1), @as(u32, @intCast(imports + 1)) });
        for (symbols, 0..) |symbol, i| {
            // no type
            record(output, l.at(.dynsym) + 24 * (i + 1), .{ symbol.name, @as(u8, if (symbol.weak) 0x20 else 0x10) });
            record(output, l.at(.rela) + 24 * i, .{
                l.address(.got) + 8 * i,
                facts.glob_dat,
                @as(u32, @intCast(i + 1)),
            });
        }
        if (versions.items.len != 0) {
            // 0 and 1 are taken: a symbol of this image, and one without a version.
            const first = 2;
            for (symbols, 1..) |symbol, i| {
                put(u16, output, l.at(.versym) + 2 * i, if (symbol.version) |at| @intCast(first + at) else 1);
            }
            for (versions.items, 0..) |m, i| record(output, l.at(.verneed) + 32 * i, .{
                // One file with one version, and where the next is.
                @as(u16, 1),
                @as(u16, 1),
                m.file,
                @as(u32, 16),
                @as(u32, if (i + 1 == versions.items.len) 0 else 32),
                m.version.hash(),
                @as(u16, 0),
                @as(u16, @intCast(first + i)),
                @as(u32, @intCast(m.file + m.version.file.len + 1)),
                @as(u32, 0),
            });
        }
        for (tags.items, 0..) |tag, i| record(output, l.at(.dynamic) + 16 * i, .{ tag[0], tag[1] });
    }

    for (enums.values(Site)) |site| {
        for (switch (site) {
            .data => input.global_patches,
            .slot => input.extern_patches,
            .thread => input.thread_patches,
        }) |p| {
            const len = if (p.part == .site) site.len(machine) else 4;
            if (@as(usize, p.offset) + len > input.code.len or (machine == .aarch64 and p.offset % 4 != 0)) {
                return error.InvalidPatch;
            }
            // Any other instruction would take the slot for the function.
            if (site == .slot and machine == .x86_64) {
                const before = input.code[0..p.offset];
                if (!x86_64.readsSlot(before)) return error.InvalidPatch;
            }
            const target: i64 = switch (site) {
                .data => if (p.target <= globals.len)
                    @intCast(l.address(.data) + p.target)
                else
                    return error.InvalidPatch,
                .slot => if (p.target < input.extern_syms.len)
                    @intCast(l.address(.got) + 8 * @as(u64, p.target))
                else
                    return error.InvalidPatch,
                .thread => blk: {
                    const offset = try input.threads.offset(p.target);
                    break :blk tls.?.fromPointer(machine) + offset + p.more;
                },
            };
            if (p.part != .site) {
                if (machine != .aarch64 or (site == .thread and p.part == .page)) return error.InvalidPatch;
                const bytes = text[p.offset..][0..4];
                const word = mem.readInt(u32, bytes, .little);
                const value: u64 = @intCast(target);
                put(u32, bytes, 0, switch (p.part) {
                    .site => unreachable,
                    .page, .low => enc.half(word, p.part == .low, l.address(.text) + p.offset, value) orelse
                        return error.InvalidPatch,
                    .high, .upper, .lower => if (site == .thread)
                        distance(word, p.part, value) orelse return error.ThreadLocalsTooLarge
                    else
                        return error.InvalidPatch,
                });
                continue;
            }
            try site.write(machine, text[p.offset..][0..len], p.rd, l.address(.text) + p.offset, target);
        }
    }
    if (input.fields.len != 0) {
        const layout: @import("x86_64/fields.zig").Layout = .{
            .failed = input.failed_field,
            .code = l.address(.text),
            .data = l.address(.data),
            .got = if (linked) l.address(.got) else 0,
            .threads = input.threads,
            .tp = if (tls) |thread_locals| thread_locals.fromPointer(machine) else 0,
        };
        try layout.apply(input.fields, text, output[l.at(.data)..][0..filled]);
    }
    // The image always loads at its base, so the addresses are final.
    var bind: usize = imports;
    for (input.data_pointers) |p| {
        const target = switch (p.target) {
            .external => |to| {
                const at = if (p.at < globals.len) l.address(.data) + p.at else l.address(.tdata) + p.at - globals.len;
                record(output, l.at(.rela) + 24 * bind, .{ at, facts.address, to.sym + 1, @as(i64, to.distance) });
                bind += 1;
                continue;
            },
            .image => |offset| if (offset <= text.len) l.address(.text) + offset else return error.InvalidPatch,
            .global => |offset| if (offset <= globals.len) l.address(.data) + offset else return error.InvalidPatch,
        };
        put(u64, output, if (p.at < globals.len) l.at(.data) + p.at else l.at(.tdata) + p.at - globals.len, target);
    }
    return output;
}

/// Code for Linux, with where each machine's compiler left its references.
pub const Compiled = union(Machine) {
    x86_64: *const x86_64.CompiledModule,
    aarch64: *const aarch64.CompiledModule,
};

pub fn emitExecutable(a: Allocator, compiled: Compiled, entry_fn: ssa.FnId) ![]u8 {
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    switch (compiled) {
        inline else => |c, machine| {
            // Patches count what the compiler emits: bytes or instructions.
            const unit = switch (machine) {
                .x86_64 => 1,
                .aarch64 => 4,
            };
            const code_len: usize = switch (machine) {
                .x86_64 => c.code_len,
                .aarch64 => @as(usize, c.code_words) * unit,
            };
            if (entry_fn >= c.fn_byte_offsets.items.len) return error.InvalidEntryFn;
            var globals: ArrayList(Patch) = .empty;
            var threads: ArrayList(Patch) = .empty;
            for (c.global_patches.items) |p| {
                const list, const target = switch (p.target) {
                    .global => |offset| .{ &globals, offset },
                    .thread => |number| .{ &threads, number },
                };
                try list.append(scratch, .{
                    .more = p.offset,
                    .offset = try math.mul(u32, p.word_idx, unit),
                    .target = target,
                    .rd = p.rd,
                    .part = p.part,
                });
            }
            const externs = try scratch.alloc(Patch, c.extern_patches.items.len);
            for (externs, c.extern_patches.items) |*to, p| {
                to.* = .{
                    .offset = try math.mul(u32, p.word_idx, unit),
                    .target = p.sym_id,
                    .rd = p.rd,
                    .part = p.part,
                };
            }
            const bytes = c.asBytes();
            const starts = c.fn_byte_offsets.items;
            const lens = c.fn_byte_lens.items;
            if (c.names.len != 0 and c.names.len != starts.len) return error.InvalidSymbol;
            const has_lens = lens.len == starts.len;
            const has_cold_split = machine == .x86_64 and c.cold_code_offset != 0;
            var monotonic = true;
            for (1..starts.len) |i| {
                if (starts[i] < starts[i - 1]) {
                    monotonic = false;
                    break;
                }
            }
            var functions: ArrayList(Function) = try .initCapacity(scratch, c.names.len);
            for (c.names, 0..) |name, i| {
                // A function that nothing calls keeps its number, but not its code.
                if (has_lens and lens[i] == 0) continue;
                const len: usize = if (has_lens and (!monotonic or has_cold_split))
                    lens[i]
                else blk: {
                    const end = if (i + 1 < starts.len) starts[i + 1] else code_len;
                    break :blk if (end > starts[i]) end - starts[i] else 0;
                };
                if (len == 0) continue;
                functions.appendAssumeCapacity(.{
                    .name = mem.cutPrefix(u8, name, "\x01") orelse name,
                    .at = starts[i],
                    .len = math.cast(u32, len) orelse return error.ImageTooLarge,
                });
            }
            return emitLinkedElf(a, machine, .{
                .functions = functions.items,
                .fields = if (machine == .x86_64) c.fields.items else &.{},
                .failed_field = if (machine == .x86_64) c.failed_field else null,
                .unwind = c.unwind,
                .code = bytes[0..code_len],
                .rodata = bytes[code_len..],
                .globals = c.globals,
                .globals_alignment = c.globals_alignment,
                .sections = c.sections,
                .entry_offset = c.fn_byte_offsets.items[entry_fn],
                .global_patches = globals.items,
                .extern_patches = externs,
                .extern_syms = c.extern_syms.items,
                .libraries = c.libraries,
                .data_pointers = c.data_pointers,
                .threads = c.threads,
                .thread_patches = threads.items,
                .needed = c.needed,
            });
        },
    }
}

pub const DebugLayout = struct {
    digest: [16]u8,
    text_addr: u64,
    text_offset: u64,
    text_size: u64,
};

/// Read `.text` placement and a deterministic 16-byte SHA-256 content digest from a 64-bit little-endian ELF image.
pub fn debugLayout(img: []const u8) error{InvalidElf}!DebugLayout {
    const invalid = error.InvalidElf;
    if (img.len < 64) return invalid;
    if (!mem.eql(u8, img[0..4], "\x7fELF") or img[4] != 2 or img[5] != 1 or img[6] != 1) return invalid;
    const kind = mem.readInt(u16, img[16..18], .little);
    if (kind != @backingInt(elf.ET.EXEC) and kind != @backingInt(elf.ET.DYN)) return invalid;
    const arch = mem.readInt(u16, img[18..20], .little);
    if (arch != @backingInt(elf.EM.X86_64) and arch != @backingInt(elf.EM.AARCH64)) return invalid;
    const shoff = mem.readInt(u64, img[40..48], .little);
    const shentsize = mem.readInt(u16, img[58..60], .little);
    const shnum = mem.readInt(u16, img[60..62], .little);
    const shstrndx = mem.readInt(u16, img[62..64], .little);
    if (shoff < 64 or shentsize < 64 or shnum == 0) return invalid;
    if (shstrndx == 0 or shstrndx >= shnum or shstrndx >= 0xff00) return invalid;
    const sh_bytes = math.mul(u64, shentsize, shnum) catch return invalid;
    const sh_end = math.add(u64, shoff, sh_bytes) catch return invalid;
    if (sh_end > img.len) return invalid;

    const str_hdr_off: usize = @intCast(shoff + @as(u64, shstrndx) * shentsize);
    if (mem.readInt(u32, img[str_hdr_off + 4 ..][0..4], .little) != elf.SHT_STRTAB) return invalid;
    const str_off = mem.readInt(u64, img[str_hdr_off + 24 ..][0..8], .little);
    const str_size = mem.readInt(u64, img[str_hdr_off + 32 ..][0..8], .little);
    const str_end = math.add(u64, str_off, str_size) catch return invalid;
    if (str_end > img.len) return invalid;
    const shstr = img[@intCast(str_off)..@intCast(str_end)];

    const text_flags = elf.SHF_ALLOC | elf.SHF_EXECINSTR;
    var found: ?struct { addr: u64, offset: u64, size: u64 } = null;
    for (0..shnum) |i| {
        const hdr_off: usize = @intCast(shoff + @as(u64, i) * shentsize);
        const name_off = mem.readInt(u32, img[hdr_off..][0..4], .little);
        if (name_off >= shstr.len) return invalid;
        const nul = mem.findScalarPos(u8, shstr, name_off, 0) orelse return invalid;
        if (!mem.eql(u8, shstr[name_off..nul], ".text")) continue;
        if (found != null) return invalid;
        const sh_type = mem.readInt(u32, img[hdr_off + 4 ..][0..4], .little);
        const sh_flags = mem.readInt(u64, img[hdr_off + 8 ..][0..8], .little);
        if (sh_type != elf.SHT_PROGBITS or (sh_flags & text_flags) != text_flags) return invalid;
        const addr = mem.readInt(u64, img[hdr_off + 16 ..][0..8], .little);
        const offset = mem.readInt(u64, img[hdr_off + 24 ..][0..8], .little);
        const size = mem.readInt(u64, img[hdr_off + 32 ..][0..8], .little);
        if (size == 0) return invalid;
        const file_end = math.add(u64, offset, size) catch return invalid;
        if (file_end > img.len) return invalid;
        _ = math.add(u64, addr, size) catch return invalid;
        found = .{ .addr = addr, .offset = offset, .size = size };
    }
    const text = found orelse return invalid;
    var full: [32]u8 = undefined;
    std.crypto.hash.sha2.Sha256.hash(img, &full, .{});
    return .{
        .digest = full[0..16].*,
        .text_addr = text.addr,
        .text_offset = text.offset,
        .text_size = text.size,
    };
}
