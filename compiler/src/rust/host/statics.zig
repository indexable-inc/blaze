//! Which calls of a batch changed the statics of the macro program. Rust runs all calls of one macro crate in one
//! process, so a macro can remember an earlier call (`#[enum_dispatch]` does), and expander.zig has to know which
//! ones matter. Runs in the guest, on the writable data of the program's image.
//!
//! Most changes only initialise something: a flag of proc-macro2, a `Once` of std. After all answers are made, the
//! statics go back to how the first call found them and each macro runs twice on no tokens. A word that the first
//! of these runs sets and the second leaves alone does not depend on a call, so setting it to that is no change.
//!
//! Every mistake but one makes a key longer than needed. The one: state that no static shows. That is a
//! thread-local, or memory behind a pointer that stays the same.
const std = @import("std");
const builtin = @import("builtin");
const A = std.mem.Allocator;
const mem = std.mem;
const os_fast = @import("../../fast/os_fast.zig");
const ArrayList = std.ArrayList;
const Word = usize;

const Change = struct { word: u32, call: u32, from: Word, to: Word };

pub const Statics = struct {
    a: A,
    /// The live words, one slice for each writable segment.
    live: []const []Word,
    /// By word: before the first call, and after the last one that was looked at.
    first: []Word,
    last: []Word,
    changes: ArrayList(Change) = .empty,

    /// `inside` is any address in the image.
    pub fn of(a: A, inside: *const anyopaque) !Statics {
        if (builtin.os.tag == .linux) {
            var it: Elf = .{ .a = a, .inside = @intFromPtr(inside) };
            try std.posix.dl_iterate_phdr(&it, error{OutOfMemory}, Elf.see);
            return if (it.live.items.len == 0) error.UnknownMacroImage else start(a, it.live.items);
        }
        if (builtin.os.tag == .windows) return windowsOf(a, inside);
        if (builtin.os.tag != .macos) return error.UnsupportedMacroSystem;
        const macho = std.macho;
        const header: *const macho.mach_header_64 =
            @ptrCast(@alignCast(std.c._dyld_get_image_header_containing_address(inside) orelse
                return error.UnknownMacroImage));
        if (header.magic != macho.MH_MAGIC_64) return error.UnknownMacroImage;
        const commands = @as([*]const u8, @ptrCast(header)) + @sizeOf(macho.mach_header_64);
        const base = @intFromPtr(header);
        var text: ?u64 = null;
        for ([_]bool{ true, false }) |finding| {
            var live: ArrayList([]Word) = .empty;
            var at: usize = 0;
            for (0..header.ncmds) |_| {
                const command: *const macho.load_command = @ptrCast(@alignCast(commands + at));
                defer at += command.cmdsize;
                if (command.cmd != .SEGMENT_64) continue;
                const segment: *const macho.segment_command_64 = @ptrCast(@alignCast(command));
                if (finding) {
                    if (mem.eql(u8, segment.segName(), "__TEXT")) text = segment.vmaddr;
                } else if (segment.initprot.WRITE and segment.vmsize != 0) {
                    const from: [*]Word = @ptrFromInt(base +% (segment.vmaddr -% (text orelse
                        return error.UnknownMacroImage)));
                    try live.append(a, from[0..@intCast(segment.vmsize / @sizeOf(Word))]);
                }
            }
            if (!finding) return start(a, live.items);
        }
        unreachable;
    }

    fn start(a: A, live: []const []Word) !Statics {
        var n: usize = 0;
        for (live) |part| n += part.len;
        if (n > std.math.maxInt(u32)) return error.MacroImageTooLarge;
        const s: Statics = .{ .a = a, .live = live, .first = try a.alloc(Word, n), .last = try a.alloc(Word, n) };
        s.copy(s.first);
        @memcpy(s.last, s.first);
        return s;
    }

    fn copy(s: *const Statics, to: []Word) void {
        var at: usize = 0;
        for (s.live) |part| {
            @memcpy(to[at..][0..part.len], part);
            at += part.len;
        }
    }

    /// Notes what call `number` changed since the last note.
    pub fn after(s: *Statics, number: u32) !void {
        // Most of the data never changes, so whole blocks compare first.
        const block = 512;
        var base: usize = 0;
        for (s.live) |part| {
            var at: usize = 0;
            while (at < part.len) : (at += block) {
                const end = @min(part.len, at + block);
                const old = s.last[base + at .. base + end];
                if (mem.eql(Word, part[at..end], old)) continue;
                for (part[at..end], old, base + at..) |now, *was, word| {
                    if (now != was.*) {
                        try s.changes.append(s.a, .{
                            .word = @intCast(word),
                            .call = number,
                            .from = was.*,
                            .to = now,
                        });
                        was.* = now;
                    }
                }
            }
            base += part.len;
        }
    }

    /// Puts back what the calls changed. Only those words, since others may belong to the loader.
    fn restore(s: *Statics) void {
        for (s.changes.items) |c| {
            var word: usize = c.word;
            for (s.live) |part| {
                if (word < part.len) {
                    part[word] = s.first[c.word];
                    break;
                }
                word -= part.len;
            }
        }
    }

    /// Sets `changed` for every call that modified any static word, without probing on empty tokens.
    pub fn markAllChanged(s: *const Statics, changed: []bool) void {
        @memset(changed, false);
        for (s.changes.items) |c| changed[c.call] = true;
    }

    /// Sets `changed` for the calls that changed more than an initialisation does. `probe.run()` runs every macro of
    /// the batch on no tokens. Nothing may follow it in this process.
    pub fn judge(s: *Statics, probe: anytype, changed: []bool) !void {
        @memset(changed, false);
        if (s.changes.items.len == 0) return;
        s.restore();
        try probe.run();
        const once = try s.a.alloc(Word, s.first.len);
        s.copy(once);
        try probe.run();
        const twice = try s.a.alloc(Word, s.first.len);
        s.copy(twice);
        for (s.changes.items) |c| {
            const w = c.word;
            const set = once[w] == twice[w] and
                c.from == s.first[w] and
                (c.to == once[w] or (allocated(c.to) and allocated(once[w])));
            if (!set) changed[c.call] = true;
        }
    }
};

/// Finds the writable segments of the image that has the address `inside`, and the end of the first image, the program.
const Elf = struct {
    a: A = undefined,
    inside: usize = 0,
    end: usize = 0,
    live: ArrayList([]Word) = .empty,

    fn see(info: *std.posix.dl_phdr_info, _: usize, e: *Elf) error{OutOfMemory}!void {
        const all = info.phdr[0..info.phnum];
        const first = e.end == 0;
        var has = false;
        for (all) |p| {
            if (p.type == .LOAD) {
                const from = info.addr +% p.vaddr;
                if (first) e.end = @max(e.end, from + p.memsz);
                if (e.inside >= from and e.inside < from + p.memsz) has = true;
            }
        }
        if (has) {
            for (all) |p| {
                if (p.type == .LOAD and p.flags.W) {
                    const from = mem.alignForward(usize, info.addr +% p.vaddr, @sizeOf(Word));
                    const to = mem.alignBackward(usize, info.addr +% p.vaddr + p.memsz, @sizeOf(Word));
                    if (to > from) {
                        try e.live.append(e.a, @as([*]Word, @ptrFromInt(from))[0 .. (to - from) / @sizeOf(Word)]);
                    }
                }
            }
        }
    }
};

const MemoryBasicInformation = extern struct {
    base_address: ?*anyopaque,
    allocation_base: ?*anyopaque,
    allocation_protect: u32,
    partition_id: u16,
    region_size: usize,
    state: u32,
    protect: u32,
    type_: u32,
};

fn windowsOf(a: A, inside: *const anyopaque) !Statics {
    const Win = os_fast.Win;
    var mod: ?std.os.windows.HANDLE = null;
    // GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS (0x4) | GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT (0x2)
    if (Win.GetModuleHandleExW(0x6, inside, &mod) == .FALSE) return error.UnknownMacroImage;
    const base = @intFromPtr(mod orelse return error.UnknownMacroImage);
    const dos: [*]const u8 = @ptrFromInt(base);
    if (mem.readInt(u16, dos[0..2], .little) != 0x5A4D) return error.UnknownMacroImage;
    const e_lfanew = mem.readInt(u32, dos[0x3C..0x40], .little);
    const pe = dos + e_lfanew;
    if (mem.readInt(u32, pe[0..4], .little) != 0x00004550) return error.UnknownMacroImage;
    const num_sections = mem.readInt(u16, pe[6..8], .little);
    const opt_size = mem.readInt(u16, pe[20..22], .little);
    const sections = pe + 24 + opt_size;
    var live: ArrayList([]Word) = .empty;
    for (0..num_sections) |i| {
        const sec = sections + i * 40;
        const characteristics = mem.readInt(u32, sec[36..40], .little);
        if (characteristics & 0x80000000 == 0) continue; // IMAGE_SCN_MEM_WRITE
        const virtual_size = mem.readInt(u32, sec[8..12], .little);
        const virtual_address = mem.readInt(u32, sec[12..16], .little);
        if (virtual_size == 0) continue;
        var addr = base + virtual_address;
        const limit = addr + virtual_size;
        while (addr < limit) {
            var mbi: MemoryBasicInformation = undefined;
            if (Win.VirtualQuery(@ptrFromInt(addr), &mbi, @sizeOf(MemoryBasicInformation)) == 0) break;
            const region_start = @intFromPtr(mbi.base_address orelse break);
            const region_end = region_start +| mbi.region_size;
            if (region_end <= addr) break;
            const end = @min(limit, region_end);
            const protect = mbi.protect & 0xFF;
            const writable = protect == 0x04 or protect == 0x08 or protect == 0x40 or protect == 0x80;
            if (mbi.state == 0x1000 and (mbi.protect & 0x100) == 0 and writable) {
                const from = mem.alignForward(usize, addr, @sizeOf(Word));
                const to = mem.alignBackward(usize, end, @sizeOf(Word));
                if (to > from) {
                    try live.append(a, @as([*]Word, @ptrFromInt(from))[0 .. (to - from) / @sizeOf(Word)]);
                }
            }
            addr = end;
        }
    }
    return if (live.items.len == 0) error.UnknownMacroImage else Statics.start(a, live.items);
}

/// Two runs get different addresses for the same thing.
fn allocated(word: Word) bool {
    if (word % 16 != 0 or word == 0) return false;
    if (builtin.os.tag == .macos) return std.c.malloc_size(@ptrFromInt(word)) != 0;
    if (builtin.os.tag == .windows) {
        const Win = os_fast.Win;
        var mbi: MemoryBasicInformation = undefined;
        if (Win.VirtualQuery(@ptrFromInt(word), &mbi, @sizeOf(MemoryBasicInformation)) == 0) return false;
        // MEM_COMMIT (0x1000) and MEM_PRIVATE (0x20000)
        return mbi.state == 0x1000 and mbi.type_ == 0x20000;
    }
    // Nothing says it of any address here. The heap of the first thread starts behind the program and ends at the
    // break. One elsewhere is taken for state, and then only the key is longer than needed.
    var program: Elf = .{};
    std.posix.dl_iterate_phdr(&program, error{OutOfMemory}, Elf.see) catch return false;
    return word >= program.end and word < @intFromPtr(os_fast.sbrk(0));
}

test "rust.host statics tell state from what is only initialised" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const Data = struct {
        /// A flag, a counter, an allocation made once, the last input, and one that only some inputs set.
        words: [2048]Word = @splat(0),
        boxes: [8]usize = undefined,
        used: usize = 0,

        fn call(d: *@This(), input: Word) !void {
            d.words[0] = 2;
            if (input >= 10) d.words[700] += 1;
            if (d.words[900] == 0) {
                const box = std.c.malloc(32) orelse return error.OutOfMemory;
                d.boxes[d.used] = @intFromPtr(box);
                d.used += 1;
                d.words[900] = @intFromPtr(box);
            }
            if (input >= 20) d.words[2047] = input;
            if (input >= 30) d.words[1] = 1;
        }

        pub fn run(d: *@This()) !void {
            try d.call(0);
        }
    };
    for ([_]struct { []const Word, []const bool }{
        // Only what every call does.
        .{ &.{ 1, 2, 3 }, &.{ false, false, false } },
        .{ &.{ 1, 10, 2 }, &.{ false, true, false } },
        // The same value again is no change, but the counter counts.
        .{ &.{ 20, 1, 30 }, &.{ true, false, true } },
        .{ &.{1}, &.{false} },
    }) |case| {
        var d: Data = .{};
        defer for (d.boxes[0..d.used]) |box| std.c.free(@ptrFromInt(box));
        var s = try Statics.start(arena.allocator(), &.{ d.words[0..1000], d.words[1000..] });
        for (case[0], 0..) |input, i| {
            try d.call(input);
            try s.after(@intCast(i));
        }
        var changed: [3]bool = undefined;
        try s.judge(&d, changed[0..case[0].len]);
        try t.expectEqualSlices(bool, case[1], changed[0..case[0].len]);
    }
    // A counter that every call bumps is state, though the empty call bumps it too.
    const Counter = struct {
        words: [1]Word = .{0},

        pub fn run(d: *@This()) !void {
            d.words[0] += 1;
        }
    };
    var d: Counter = .{};
    var s = try Statics.start(arena.allocator(), &.{&d.words});
    try d.run();
    try s.after(0);
    var changed: [1]bool = undefined;
    try s.judge(&d, &changed);
    try t.expect(changed[0]);
    // Of a real image, its own data.
    const own = struct {
        var word: Word = 5;
    };
    var real = try Statics.of(arena.allocator(), &own.word);
    @as(*volatile Word, &own.word).* = 6;
    try real.after(0);
    for (real.changes.items) |c| {
        if (c.from == 5 and c.to == 6) break;
    } else return error.StaticNotSeen;
}
